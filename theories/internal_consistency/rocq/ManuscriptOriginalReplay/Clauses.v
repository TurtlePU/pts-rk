(** Original clause dispatch on a live deletion or weakening request. *)
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFundedReplay Require Rules Dispatch.
From ManuscriptFundedStructural Require Sort Empty Extend Logical.
From ManuscriptFundedBinders Require Endpoint.
From ManuscriptFundedVariable Require Endpoint.
From ManuscriptFundedAppEquality Require Endpoint.
From ManuscriptFundedChange Require Conversion.
From ManuscriptFundedSource Require Endpoint.

Theorem dispatch (k:RuleGraph.instruction):Rules.at_rule k.
Proof.
 destruct k.
 - exact Empty.rule.
 - exact Extend.rule.
 - exact Sort.rule.
 - exact ManuscriptFundedVariable.Endpoint.rule.
 - exact ManuscriptFundedBinders.Endpoint.product.
 - exact ManuscriptFundedBinders.Endpoint.abstraction.
 - exact(Rules.recovered false(fun G mode=>ManuscriptFundedSource.Endpoint.from_ready G false mode)).
 - exact(Conversion.rule false).
 - exact Logical.refl.
 - exact Logical.sym.
 - exact Logical.trans.
 - exact(Rules.recovered true(fun G mode=>ManuscriptFundedSource.Endpoint.from_ready G true mode)).
 - exact ManuscriptFundedBinders.Endpoint.product_equality.
 - exact ManuscriptFundedBinders.Endpoint.lambda_equality.
 - exact ManuscriptFundedAppEquality.Endpoint.rule.
 - exact(Conversion.rule true).
Qed.
Print Assumptions dispatch.

Definition covered:Dispatch.remaining:=fun k _ _=>dispatch k.
