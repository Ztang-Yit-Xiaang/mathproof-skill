"""In-memory miniF2F sampler audit using only synthetic rows."""

import importlib.util
import json
import unittest
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "minif2f_sample.py"
spec = importlib.util.spec_from_file_location("minif2f_sample", SCRIPT)
sampler = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sampler)

# Precomputed SHA-256 order of BM-003/v1/<name> for suffixes 0..6.
# Reserve the lowest hash for the test split, then take the next four.
CASES = (
    ("mathd_algebra_", 5, (0, 6, 2, 4)),
    ("mathd_numbertheory_", 2, (5, 1, 6, 0)),
    ("", 3, (6, 1, 2, 0)),
)


def sample(rows):
    raw = "\n".join(map(json.dumps, rows)).encode()
    with patch.object(sampler, "SHA256", sha256(raw).hexdigest()):
        return sampler.sample(raw)


class SampleTests(unittest.TestCase):
    def setUp(self):
        self.rows, self.expected = [], []
        for prefix, held_out, picks in CASES:
            names = [f"{prefix}synthetic_{i}" for i in range(7)]
            self.expected.extend((names[i], prefix or "other") for i in picks)
            for i, name in enumerate(names):
                self.rows.append({
                    "name": name, "split": "test" if i == held_out else "valid",
                    "header": sampler.HEADER, "informal statement": f"Prompt {name}",
                    "formal_statement": f"theorem {name} : True := by",
                })

    def test_digest_mismatch_before_json(self):
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            sampler.sample(b"invalid JSON")

    def test_four_lowest_validation_hashes_per_stratum_in_order(self):
        result = sample(self.rows)
        self.assertEqual([(r["name"], r["stratum"]) for r in result], self.expected)
        self.assertEqual(sample(reversed(self.rows)), result)

    def test_proofs_neither_filter_nor_leak(self):
        plain = sample(self.rows)
        fields = ("proof", "formal_proof", "informal proof", "solution")
        for i, row in enumerate(self.rows):
            marker = "SYNTHETIC_ONLY" if i % 2 else ""
            row.update(dict.fromkeys(fields, marker))
        self.assertEqual(sample(self.rows), plain)
        for row in plain:
            self.assertEqual(set(row), {"name", "stratum", "theorem", "prop", "informal"})

    def test_corrupt_selected_header(self):
        self.rows[-1]["header"] += "-- altered"
        with self.assertRaisesRegex(ValueError, "header"):
            sample(self.rows)

    def test_ledger_binders_and_original_theorem(self):
        name = self.rows[0]["name"]
        binders = "(x : Nat) (h : (x : Nat) = x)"
        theorem = f"theorem {name}\n  {binders} :\n    (x : Nat) = x := by"
        self.rows[0]["formal_statement"] = theorem
        nested, bare = sample(self.rows)[:2]
        self.assertEqual(nested["theorem"], theorem)
        self.assertEqual(nested["prop"], f"∀ {binders}, (x : Nat) = x")
        self.assertEqual(nested["informal"], f"Prompt {name}")
        self.assertEqual(bare["prop"], "True")

    def test_padding_after_by_stays_in_the_checked_declaration(self):
        name = self.rows[0]["name"]
        original = f"theorem {name} : True := by \t"
        self.rows[0]["formal_statement"] = original + "\n  sorry"
        row = sample(self.rows)[0]
        self.assertEqual(row["theorem"], original)
        self.assertEqual(row["prop"], "True")

    def test_old_summation_separator_updates_both_views_only(self):
        name = self.rows[0]["name"]
        theorem = f"theorem {name} (s : Finset ℕ) : (∑ i in s, i) = (∑ j ∈ s, j) := by"
        self.rows[0]["formal_statement"] = theorem
        row = sample(self.rows)[0]
        self.assertEqual(row["theorem"], theorem.replace(" i in ", " i ∈ "))
        self.assertEqual(row["prop"], "∀ (s : Finset ℕ), (∑ i ∈ s, i) = (∑ j ∈ s, j)")

    def test_inline_placeholder_never_reaches_the_model(self):
        name = self.rows[0]["name"]
        declaration = f"theorem {name} : True := by"
        self.rows[0]["formal_statement"] = declaration + " sorry"
        self.assertEqual(sample(self.rows)[0]["theorem"], declaration)
        for extra in (" sorry sorry", " sorry\n  sorry", " trivial", " sorry -- note"):
            self.rows[0]["formal_statement"] = declaration + extra
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                sample(self.rows)

    def test_malformed_declarations(self):
        for decl in (
            "theorem wrong : True := by",
            "theorem stub (x : Nat : True := by",
            "theorem stub {x : Nat} : True := by",
            "theorem stub : True := by MARKER",
            "theorem stub : True := by trivial\ntheorem extra : True := by",
        ):
            with self.subTest(decl=decl), self.assertRaises(ValueError):
                sampler.proposition("stub", decl)
