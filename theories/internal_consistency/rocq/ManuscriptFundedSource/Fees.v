(** The local replay bill depends on the original raw width and the
    selected syntax budget. Both clauses use the same offset table. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeCarrier ArithmeticOffsetShiftEnvelopes.
From ManuscriptCutOffset Require Bank.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition conditions(e:env):=And(Le(it 1024(e 1))(e 7))
 (And(Le(it 1024(e 7))(e 5))(Eq(e 19)(Bank.images(e 1)))).
Lemma moved e f:rename_formula f(conditions e)=conditions(act f e).
Proof. unfold conditions,Bank.images,Bank.source;cbn [rename_formula];
 rewrite !ArithmeticTermTowerBounds.iterate_rename,ArithmeticOffsetShiftEnvelopes.limit_rename,
 ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma applied e f:subst_formula f(conditions e)=conditions(fun i=>subst_term f(e i)).
Proof. unfold conditions,Bank.images,Bank.source;cbn [subst_formula];
 rewrite !ArithmeticTermTowerBounds.iterate_subst,ArithmeticOffsetShiftEnvelopes.limit_subst,
 ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
