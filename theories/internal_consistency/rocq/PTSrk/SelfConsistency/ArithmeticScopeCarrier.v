(** A single larger carrier covers every Scope query on source-bounded fields.
    Shift preservation then applies even to a replacement discarded later. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticModelCarrier ArithmeticShiftScope.
Module ArithmeticScopeCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition scope_limit B:=invoke Scope [B;B].
Lemma scope_limit_rename B f : rename_term f (scope_limit B)=scope_limit (rename_term f B).
Proof. unfold scope_limit;rewrite invoke_rename;reflexivity. Qed.
Lemma scope_limit_subst B s : subst_term s (scope_limit B)=scope_limit (subst_term s B).
Proof. unfold scope_limit;rewrite invoke_subst;reflexivity. Qed.
Definition field_limit G B n t (HN:derives G (Le n B)) (HT:derives G (Le t B)) :
  derives G (Le (invoke Scope [n;t]) (scope_limit B)).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply reflexive]]]. Defined.
Definition carrier_bound G B W (HC:derives G (Le (scope_limit B) W)) : derives G (Le B W).
Proof. eapply transitive;[exact (call_field G Scope [B;B] 0)|exact HC]. Defined.
Definition head_bound G B W n t (HC:derives G (Le (scope_limit B) W))
  (HN:derives G (Le n B)) (HT:derives G (Le t B)) : derives G (Le (invoke Scope [n;t]) W).
Proof. eapply transitive;[exact (field_limit G B n t HN HT)|exact HC]. Defined.
Definition lift_fact G B W S T op xs (HC:derives G (Le (scope_limit B) W))
  (HS:derives G (model B S (Succ B))) (HT:derives G (model W T (Succ W)))
  (HF:derives G (fact S (Succ B) op xs)) : derives G (fact T (Succ W) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G B W S T op xs (carrier_bound G B W HC) HS HT HF). Defined.
Definition lift_scope G B W S T n k v u (HC:derives G (Le (scope_limit B) W))
  (HS:derives G (model B S (Succ B))) (HT:derives G (model W T (Succ W)))
  (HN:derives G (Le (Succ n) B)) (HV:derives G (fact T (Succ W) Scope [n;v]))
  (HF:derives G (fact S (Succ B) Shift [k;v;u])) : derives G (fact T (Succ W) Scope [Succ n;u]).
Proof.
  eapply ArithmeticShiftScope.scope_shift;[exact HT|exact HV|eapply lift_fact;eassumption|].
  eapply head_bound;[exact HC|exact HN|].
  apply reflects;exact (field_bound G S (Succ B) Shift [k;v;u] 2 HF).
Defined.
End ArithmeticScopeCarrier.
Print Assumptions ArithmeticScopeCarrier.head_bound.
Print Assumptions ArithmeticScopeCarrier.lift_fact.
Print Assumptions ArithmeticScopeCarrier.lift_scope.
