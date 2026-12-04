(** Original variable adapter. The cut and weakening lookup transports are
    the two raw operations at a surviving index. *)
From ManuscriptFundedVariable Require Dispatch Visit Hit.
From ManuscriptFundedVariable Require CutLookup WeakLookup.
From ManuscriptFundedReplay Require Rules.
From ManuscriptFormationGraph Require RuleGraph.
Theorem from_lookups (cut:Visit.surviving true)(weak:Visit.surviving false):Rules.at_rule RuleGraph.variable.
Proof. exact(Dispatch.rule Hit.offsets cut weak). Qed.
Print Assumptions from_lookups.

Theorem rule:Rules.at_rule RuleGraph.variable.
Proof. exact(from_lookups CutLookup.at_site WeakLookup.at_site). Qed.
Print Assumptions rule.
