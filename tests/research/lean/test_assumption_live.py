"""S2.4.T1.2 on real Lean: binders recorded from a frozen statement. Needs Lean and Mathlib; runs in lean.yml.

REQ-018's scenario: a class standing for a paper's theorem, `[Cited]`, is a local-headed binder that
must be matched, and stays unmatched (a citation) until an assumption records it. In linear-004's
invertible repair, the library classes `Fintype n` and `DecidableEq n` need no assumption, while
`Nonempty n`, `IsUnit A`, and `A * A = 0` are hypotheses.
"""

import unittest
from pathlib import Path

from _lean_support import ACTOR, REPO_PROJECT, temp_dir
from mathproof_core import statement as st
from mathproof_core import witness as wt
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status

CITED = "∀ [Cited] (n : ℕ), 1 ≤ n → (1 : ℕ) = 2"
INVERTIBLE = ("∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ), "
              "IsUnit A → A * A = 0 → A = 0")


class BindersLiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = temp_dir()
        cls.ledger = Ledger.init(Path(cls._tmp.name) / "ledger")
        for claim, name, prop, preamble in (("r/cited", "cited_claim", CITED, "class Cited : Prop"),
                                            ("r/invertible", "invertible_repair", INVERTIBLE, "")):
            cls.ledger.append("claim_created", claim, {"text": prop, "kind": "theorem"}, ACTOR)
            st.record_statement(cls.ledger, claim, name, prop, preamble, actor=ACTOR)
        cls.cited = wt.record_binders(cls.ledger, "r/cited", REPO_PROJECT)["data"]["binders"]
        cls.invertible = wt.record_binders(cls.ledger, "r/invertible", REPO_PROJECT)["data"]["binders"]

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def test_cited_class_is_a_local_headed_binder(self):
        first = self.cited[0]
        self.assertEqual((first["type"], first["binder"], first["local_head"]), ("Cited", "instance", True))
        self.assertEqual([b["prop"] for b in self.cited], [True, False, True])

    def test_unmatched_cited_class_is_listed_as_a_citation(self):
        self.ledger.append("assumption", "r/cited", {"text": "n is at least one", "standing": "hypothesis",
                                                     "origin": "statement", "change": "add",
                                                     "binder": {"index": 2, "type": self.cited[2]["type"]}}, ACTOR)
        axis = derive_status(self.ledger.read(), "r/cited", {})["axes"]["assumptions"]
        self.assertEqual((axis["state"], axis["citations"]), ("conditional", ["Cited"]))

    def test_library_classes_need_no_assumption_and_hypotheses_do(self):
        required = [b["type"] for b in self.invertible
                    if b["prop"] or (b["binder"] == "instance" and b["local_head"])]
        self.assertEqual(required, ["Nonempty n", "IsUnit A", "A * A = 0"])
        self.assertFalse(any(b["local_head"] for b in self.invertible))


if __name__ == "__main__":
    unittest.main()
