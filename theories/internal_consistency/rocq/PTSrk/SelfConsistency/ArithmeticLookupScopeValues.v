(** Both original Lookup cases obtain a scoped value in the parent context,
    then use the actual enclosing Shift. The two parent deductions are proved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticContextViewSyntax ArithmeticContextViews ArithmeticScopeCarrier ArithmeticLookupScopeSyntax.
Module ArithmeticLookupScopeValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticContextViewSyntax.ArithmeticContextViewSyntax ArithmeticContextViews.ArithmeticContextViews
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticLookupScopeSyntax.ArithmeticLookupScopeSyntax.
Definition parent_case B W R T g a x:=BAll B
  (Imp (fact (shift_term R) (Succ (shift_term B)) Context [Var 0;shift_term g])
    (Imp (fact (shift_term R) (Succ (shift_term B)) Scope [Var 0;shift_term a])
      (fact (shift_term T) (Succ (shift_term W)) Scope [Var 0;shift_term x]))).
Definition parent_zero G B W R T g a (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W))) : derives G (parent_case B W R T g a a).
Proof.
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (renaming _ _ S HL) as Hsmall;rewrite model_rename in Hsmall;cbn [rename_term] in Hsmall.
  pose proof (renaming _ _ S HM) as Hlarge;rewrite model_rename in Hlarge;cbn [rename_term] in Hlarge.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply lift_fact;[relax Hcapacity|relax Hsmall|relax Hlarge|apply here].
Defined.
Definition parent_successor G B W R T g a i x (HU:derives G (at_code B W R T g))
  (HF:derives G (fact R (Succ B) Lookup [g;i;x])) : derives G (parent_case B W R T g a x).
Proof.
  pose proof (renaming _ _ S HU) as Hprior;rewrite at_rename in Hprior.
  pose proof (renaming _ _ S HF) as Hlookup;rewrite fact_rename in Hlookup;cbn [map rename_term] in Hlookup.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply use_at;[relax Hprior|apply under,here|relax Hlookup].
Defined.
Definition after_extension G B W R T n g a x u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HG:derives G (fact R (Succ B) Context [n;binary GExtend g a]))
  (HF:derives G (fact R (Succ B) Shift [Zero;x;u])) (HP:derives G (parent_case B W R T g a x)) :
  derives G (fact T (Succ W) Scope [n;u]).
Proof.
  assert (HN:derives G (Le n B)) by (apply reflects;exact (field_bound G R (Succ B) Context [n;binary GExtend g a] 0 HG)).
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (renaming _ _ S HL) as Hsmall;rewrite model_rename in Hsmall;cbn [rename_term] in Hsmall.
  pose proof (renaming _ _ S HM) as Hlarge;rewrite model_rename in Hlarge;cbn [rename_term] in Hlarge.
  pose proof (renaming _ _ S HN) as Hlength;cbn [rename_formula] in Hlength.
  pose proof (renaming _ _ S HF) as Hshift;rewrite fact_rename in Hshift;cbn [map rename_term] in Hshift.
  pose proof (fresh_all G _ HP) as Hparent.
  eapply ex_elim;[exact (context_children G B R n g a HL HG)|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _ =>
    assert (HE:derives C (Eq (shift_term n) (Succ (Var 0)))) by (eapply and_left;eapply and_right;apply here);
    assert (HS:derives C (fact (shift_term T) (Succ (shift_term W)) Scope [Var 0;shift_term x]))
  end.
  { eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[apply under;exact Hparent|eapply and_left;apply here]|eapply and_left;eapply and_right;eapply and_right;apply here]|].
    eapply and_right;eapply and_right;eapply and_right;apply here. }
  eapply two_equal;[apply symmetry;exact HE|apply eq_reflexivity|].
  eapply lift_scope;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge| |exact HS|apply under;exact Hshift].
  eapply left_equality;[exact HE|apply under;exact Hlength].
Defined.
End ArithmeticLookupScopeValues.
Print Assumptions ArithmeticLookupScopeValues.parent_zero.
Print Assumptions ArithmeticLookupScopeValues.parent_successor.
Print Assumptions ArithmeticLookupScopeValues.after_extension.
