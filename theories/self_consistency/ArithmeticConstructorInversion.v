(** Sort/variable/product/lambda/application views of the ORIGINAL Scope,
    Shift and Substitute clauses, as instances of one EA pruning deduction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerInversion ArithmeticArgumentPruning ArithmeticCheckerFacts ArithmeticGroundHornSyntax.
Module ArithmeticConstructorInversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerInversion.ArithmeticCheckerInversion
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.
Definition scope_cases tag:=match tag with
| TSort=>[scope_sort] | TVar=>[scope_variable]
| TPi=>[scope_binder TPi] | TLam=>[scope_binder TLam] | TApp=>[scope_application] | _=>[] end.
Definition shift_cases tag:=match tag with
| TSort=>[shift_sort] | TVar=>[shift_below;shift_above]
| TPi=>[shift_binder TPi] | TLam=>[shift_binder TLam] | TApp=>[shift_application] | _=>[] end.
Definition substitution_cases tag:=match tag with
| TSort=>[subst_sort] | TVar=>[subst_below;subst_selected;subst_above]
| TPi=>[subst_binder TPi] | TLam=>[subst_binder TLam] | TApp=>[subst_application] | _=>[] end.
Ltac build_plan :=
  lazymatch goal with
  | |- plan _ _ _ [] [] => apply done
  | |- plan _ _ _ (?c::?P) (?d::?Q) =>
      tryif constr_eq c d then (apply keep;build_plan)
      else (eapply discard;[reflexivity|reflexivity|discriminate|build_plan])
  | |- plan _ _ _ (_::_) [] => eapply discard;[reflexivity|reflexivity|discriminate|build_plan]
  end.
Definition scope_plan tag : plan Scope 1 tag (selected Scope) (scope_cases tag).
Proof. destruct tag;unfold selected,scope_cases;build_plan. Defined.
Definition shift_plan tag : plan Shift 1 tag (selected Shift) (shift_cases tag).
Proof. destruct tag;unfold selected,shift_cases;build_plan. Defined.
Definition substitution_plan tag : plan Substitute 2 tag (selected Substitute) (substitution_cases tag).
Proof. destruct tag;unfold selected,substitution_cases;build_plan. Defined.
Definition scope_invert G tag V T n k t (HL:derives G (model V T n))
  (HF:derives G (fact T n Scope [k;unary tag t])) :
  derives G (program_at (scope_cases tag) V T n (invoke Scope [k;unary tag t])).
Proof. eapply checker;[apply scope_plan|reflexivity|exact HL|exact HF]. Defined.
Definition shift_invert G tag V T n k t u (HL:derives G (model V T n))
  (HF:derives G (fact T n Shift [k;unary tag t;u])) :
  derives G (program_at (shift_cases tag) V T n (invoke Shift [k;unary tag t;u])).
Proof. eapply checker;[apply shift_plan|reflexivity|exact HL|exact HF]. Defined.
Definition substitution_invert G tag V T n k v t u (HL:derives G (model V T n))
  (HF:derives G (fact T n Substitute [k;v;unary tag t;u])) :
  derives G (program_at (substitution_cases tag) V T n (invoke Substitute [k;v;unary tag t;u])).
Proof. eapply checker;[apply substitution_plan|reflexivity|exact HL|exact HF]. Defined.
End ArithmeticConstructorInversion.
Print Assumptions ArithmeticConstructorInversion.scope_plan.
Print Assumptions ArithmeticConstructorInversion.shift_plan.
Print Assumptions ArithmeticConstructorInversion.substitution_plan.
Print Assumptions ArithmeticConstructorInversion.scope_invert.
Print Assumptions ArithmeticConstructorInversion.shift_invert.
Print Assumptions ArithmeticConstructorInversion.substitution_invert.
