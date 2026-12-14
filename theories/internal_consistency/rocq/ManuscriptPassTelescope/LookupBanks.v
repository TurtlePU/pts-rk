(** Source lookup, its scope, the inner substitution, the substituted
    scope, the shifts and the final lookup use six fixed raw models. *)
From Stdlib Require Export List Lia.
From PTSrk.SelfConsistency Require Export StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticScopeCarrier
  ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier
  ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition env := nat -> term.
Definition act f (e : env) i := rename_term f (e i).
Definition rows (e : env) i := fact (e (S i)) (Succ (e i)).
Definition old (e : env) i := model (e i) (e (S i)) (Succ (e i)).
Record banks G e := {
  model_at : forall i, In i [0;2;4;6;8;10] -> derives G (old e i);
  scope_input : derives G (Le (ArithmeticScopeCarrier.scope_limit (e 0)) (e 2));
  generate : derives G (Le (ArithmeticRawSubstitutionModelSyntax.target (e 2)) (e 4));
  include_scope : derives G (Le (e 2) (e 4));
  scope_output : derives G (Le (ArithmeticScopeCarrier.scope_limit (e 4)) (e 6));
  shifting : derives G (Le (ArithmeticShiftEnvelopes.limit (e 6)) (e 8));
  square : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit (e 8)) (e 10));
  writing : derives G (Le (Workspace.price (e 8)) (e 10))
}.
Arguments model_at {_ _}. Arguments scope_input {_ _}. Arguments generate {_ _}.
Arguments include_scope {_ _}. Arguments scope_output {_ _}. Arguments shifting {_ _}.
Arguments square {_ _}. Arguments writing {_ _}.
Local Ltac take_room C := pose proof (C) as h; cbn [rename_formula] in h;
  rewrite ?ArithmeticScopeCarrier.scope_limit_rename,?ArithmeticRawSubstitutionModelSyntax.target_rename,
    ?ArithmeticShiftEnvelopes.limit_rename,?ArithmeticSubstitutionTransportCarrier.limit_rename in h; exact h.
Lemma move G J f e (m : ArithmeticSourceModelWitnesses.extends G J f) (b : banks G e) : banks J (act f e).
Proof.
  constructor.
  - intros i member; pose proof (m _ (model_at b i member)) as t; unfold old in t;
      rewrite model_rename in t; exact t.
  - take_room (m _ (scope_input b)).
  - take_room (m _ (generate b)).
  - exact (m _ (include_scope b)).
  - take_room (m _ (scope_output b)).
  - take_room (m _ (shifting b)).
  - take_room (m _ (square b)).
  - pose proof (m _ (writing b)) as t; cbn [rename_formula] in t;
    unfold Workspace.price in t; rewrite ArithmeticTermTowerBounds.iterate_rename in t; exact t.
Qed.
Definition sc G e (b : banks G e) := ArithmeticScopeCarrier.carrier_bound _ _ _ (scope_input b).
Definition bv G e (b : banks G e) := ArithmeticScopeCarrier.carrier_bound _ _ _ (scope_output b).
Definition vz G e (b : banks G e) := transitive _ _ _ _ (ArithmeticShiftEnvelopes.carrier_bound G (e 6)) (shifting b).
Definition zw G e (b : banks G e) := transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (e 8)) (writing b).
Definition bz G e (b : banks G e) := transitive _ _ _ _ (bv G e b) (vz G e b).
Definition sz G e (b : banks G e) := transitive _ _ _ _ (sc G e b)
  (transitive _ _ _ _ (include_scope b) (bz G e b)).
Definition copy G e (b : banks G e) i j (si : In i [0;2;4;6;8;10]) (sj : In j [0;2;4;6;8;10])
  (inc : derives G (Le (e i) (e j))) op xs (h : derives G (rows e i op xs)) : derives G (rows e j op xs) :=
  ArithmeticModelCarrier.original_fact G _ _ _ _ op xs inc (model_at b i si) (model_at b j sj) h.
