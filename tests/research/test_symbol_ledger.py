"""S2.4.T1.4: the symbol and notation ledger in the cost audit (REQ-015).

An `audit` event may carry `symbols`, a list of entries
`{"symbol": str, "definition": str, "domain": str, "scope": "hypotheses" | "proof"}`, one per
definition of a symbol in the claim's hypotheses or its proof. The ledger refuses any other shape;
an audit without `symbols` stays valid.

Status reads the ledger of each matched assumption's deciding audit (the latest signed one that
counts, as for the cost axes) and flags every symbol defined more than once:

- `shadowed` when its definitions span the hypotheses and the proof (the proof redefines a symbol
  of the hypotheses);
- `reused` when all its definitions are in one scope.

The flags are listed on the assumptions axis as `symbols`: `{"assumption", "symbol", "kind",
"definitions"}`, in matched-assumption order and then in the order each symbol first appears. Each
flag also gives a warning naming the symbol and the assumption. A flag does not change the axis
state, the gates, or the headline: it points a reviewer at a notation slip, such as the
triple-overloaded kappa seen in S8.5.T2, and the auditor judges its cost on the axes.
"""

import unittest

import _paths  # noqa: F401  (puts skill/scripts on the path)

from mathproof_core import status as status_module
from mathproof_core.report import render_report
from test_assumption_match import CLAIM, CLI
from test_cost_audit import AuditCase, axes


def entry(symbol, scope="hypotheses", definition=None, domain="real numbers"):
    return {"symbol": symbol, "definition": definition or f"{symbol} defined in the {scope}",
            "domain": domain, "scope": scope}


KAPPA = [entry("κ", "hypotheses", "κ is the condition number of A"),
         entry("n", "hypotheses", "n is the dimension", "naturals"),
         entry("κ", "proof", "κ is the sketch size", "naturals")]


class SymbolCase(AuditCase):
    def audit_symbols(self, text, symbols, sign=True, **kw):
        event = self.ledger.append("audit", CLAIM, {"assumption": text, "cost_axes": axes(**kw),
                                                    "symbols": symbols}, CLI)
        if sign:
            self.signed.append(self.sign(event, "audit"))
        return event

    def flagged(self, symbols_0=(), symbols_3=(), sign=True):
        env = self.proof()
        self.unwaived()
        self.match_all()
        self.audit_symbols("assumption 0", list(symbols_0))
        self.audit_symbols("assumption 3", list(symbols_3), sign=sign)
        return env

    def flags(self, env):
        return self.stubbed(env)["axes"]["assumptions"]["symbols"]


class RecordTests(SymbolCase):
    def test_an_audit_with_a_symbol_ledger_is_recorded(self):
        event = self.audit_symbols("assumption 0", KAPPA)
        self.assertEqual(event["data"]["symbols"], KAPPA)

    def test_an_audit_without_a_symbol_ledger_is_still_valid(self):
        self.assertNotIn("symbols", self.audit("assumption 0")["data"])

    def test_an_empty_ledger_is_valid(self):
        self.assertEqual(self.audit_symbols("assumption 0", [])["data"]["symbols"], [])

    def test_the_ledger_refuses_a_malformed_symbol_ledger(self):
        good = entry("κ")
        for symbols in ("κ", {"κ": good}, [good, "κ"], [{k: v for k, v in good.items() if k != "domain"}],
                        [{**good, "scope": "lemma"}], [{**good, "symbol": 3}], [{**good, "definition": None}],
                        [{**good, "extra": "x"}], [{**good, "symbol": ""}]):
            with self.subTest(symbols=symbols), self.assertRaises(ValueError):
                self.ledger.append("audit", CLAIM, {"assumption": "assumption 0", "cost_axes": axes(),
                                                    "symbols": symbols}, CLI)

    def test_derivation_version(self):
        self.assertEqual(status_module.DERIVATION_VERSION, "m1-6")


class FlagTests(SymbolCase):
    def test_no_ledger_no_flags(self):
        env = self.audited_proof()
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["symbols"], [])
        self.assertFalse(any("symbol" in w for w in status["warnings"]), status["warnings"])

    def test_distinct_symbols_are_not_flagged(self):
        env = self.flagged([entry("κ"), entry("n", "proof"), entry("k", "proof")])
        self.assertEqual(self.flags(env), [])

    def test_a_proof_redefining_a_hypothesis_symbol_is_shadowed(self):
        env = self.flagged(symbols_3=KAPPA)
        self.assertEqual(self.flags(env), [{"assumption": "assumption 3", "symbol": "κ", "kind": "shadowed",
                                            "definitions": ["κ is the condition number of A",
                                                            "κ is the sketch size"]}])

    def test_a_symbol_defined_twice_in_the_proof_is_reused(self):
        env = self.flagged([entry("u", "proof", "u is the left vector"), entry("u", "proof", "u is the update")])
        self.assertEqual(self.flags(env), [{"assumption": "assumption 0", "symbol": "u", "kind": "reused",
                                            "definitions": ["u is the left vector", "u is the update"]}])

    def test_a_symbol_defined_twice_in_the_hypotheses_is_reused(self):
        env = self.flagged([entry("A", "hypotheses", "A is the input"), entry("A", "hypotheses", "A is an event")])
        self.assertEqual([f["kind"] for f in self.flags(env)], ["reused"])

    def test_a_triple_overload_is_one_flag_with_every_definition(self):
        env = self.flagged([entry("κ", "proof", "first"), entry("κ", "hypotheses", "second"),
                            entry("κ", "proof", "third")])
        self.assertEqual(self.flags(env), [{"assumption": "assumption 0", "symbol": "κ", "kind": "shadowed",
                                            "definitions": ["first", "second", "third"]}])

    def test_flags_follow_assumption_then_symbol_order(self):
        env = self.flagged([entry("b"), entry("a"), entry("b", "proof"), entry("a", "proof")],
                           [entry("c"), entry("c")])
        self.assertEqual([(f["assumption"], f["symbol"]) for f in self.flags(env)],
                         [("assumption 0", "b"), ("assumption 0", "a"), ("assumption 3", "c")])

    def test_each_flag_gives_a_warning_naming_symbol_and_assumption(self):
        env = self.flagged(symbols_3=KAPPA)
        warnings = [w for w in self.stubbed(env)["warnings"] if "κ" in w]
        self.assertEqual(len(warnings), 1, warnings)
        self.assertIn("shadowed", warnings[0])
        self.assertIn("assumption 3", warnings[0])

    def test_an_unsigned_audit_ledger_is_not_read(self):
        env = self.flagged(symbols_3=KAPPA, sign=False)
        self.assertEqual(self.flags(env), [])

    def test_only_the_deciding_audit_ledger_is_read(self):
        env = self.flagged(symbols_3=KAPPA)
        self.audit_symbols("assumption 3", [entry("κ"), entry("k", "proof")])
        self.assertEqual(self.flags(env), [])
        self.audit("assumption 3")
        self.assertEqual(self.flags(env), [])

    def test_an_audit_of_an_unmatched_text_is_not_read(self):
        env = self.audited_proof()
        self.audit_symbols("n is at least one", KAPPA)
        self.assertEqual(self.flags(env), [])

    def test_a_flag_changes_no_state_gate_or_headline(self):
        env = self.flagged(symbols_3=KAPPA)
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "all-matched")
        self.assertEqual((status["headline"], status["verdict"]), ("established", "VALID"))
        self.assertEqual(status["blocked"], [])

    def test_a_failing_audit_still_reports_its_flags(self):
        env = self.flagged(symbols_3=KAPPA)
        self.audit_symbols("assumption 3", KAPPA, fail=("consistency",))
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "audit-failed")
        self.assertEqual([f["symbol"] for f in status["axes"]["assumptions"]["symbols"]], ["κ"])

    def test_no_binders_no_flags(self):
        self.audit_symbols("assumption 3", KAPPA)
        self.assertEqual(self.axis()["symbols"], [])


class ReportTests(SymbolCase):
    def test_report_shows_the_flag(self):
        self.record()
        self.match_all()
        self.audit_symbols("assumption 3", KAPPA)
        report = render_report(self.ledger, CLAIM, {"signed": self.signed})
        self.assertIn("symbols: κ shadowed (assumption 3)", report)


if __name__ == "__main__":
    unittest.main()
