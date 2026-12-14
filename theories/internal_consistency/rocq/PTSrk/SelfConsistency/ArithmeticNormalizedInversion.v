(** Source-constructor and certificate-constructor views of the auxiliary
    relations, obtained by actual EA pruning of their literal clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticRelativeHornActions ArithmeticRelativeArgumentPruning
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticNormalizedInversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition weak_cases tag:=match tag with TApp=>[target_beta;target_function]|_=>[] end.
Definition atomic_cases tag:=match tag with
|TSort=>[read_sort]|TVar=>[read_variable]|TPi=>[read_product]|TApp=>[read_application]|_=>[] end.
Definition normal_script_cases tag:=match tag with
|CVar=>[read_atomic]|CAbstraction=>[read_lambda]|CConversion=>[read_expand]|_=>[] end.
Ltac build_plan:=lazymatch goal with
| |-plan _ _ _ [] []=>apply done
| |-plan _ _ _ (?r::?P) (?s::?Q)=>
  tryif constr_eq r s then (apply keep;build_plan)
  else (eapply discard;[reflexivity|reflexivity|discriminate|build_plan])
| |-plan _ _ _ (_::_) []=>eapply discard;[reflexivity|reflexivity|discriminate|build_plan]
end.
Definition weak_plan tag : plan (slot WeakTarget) 1 tag (selected WeakTarget) (weak_cases tag).
Proof. destruct tag;unfold selected,weak_cases;build_plan. Defined.
Definition atomic_plan tag : plan (slot ReadA) 1 tag (selected ReadA) (atomic_cases tag).
Proof. destruct tag;unfold selected,atomic_cases;build_plan. Defined.
Definition normal_script_plan tag : plan (slot ReadN) 2 tag (selected ReadN) (normal_script_cases tag).
Proof. destruct tag;unfold selected,normal_script_cases;build_plan. Defined.
Definition selected_view G op field tag Q (HP:plan (slot op) field tag (selected op) Q) V R m T n xs a
  (HQ:nth field xs Zero=unary tag a) (HL:derives G (model V R m T n)) (HF:derives G (fact T n op xs)) :
  derives G (program_at Q V R m T n (query op xs)).
Proof. eapply prune;[exact HP|exact HQ|exact (ArithmeticNormalizedFacts.invert G op V R m T n xs HL HF)]. Defined.
Definition weak_invert G tag V R m T n k t d u (HL:derives G (model V R m T n))
  (HF:derives G (fact T n WeakTarget [k;unary tag t;d;u])) :
  derives G (program_at (weak_cases tag) V R m T n (query WeakTarget [k;unary tag t;d;u])).
Proof. eapply selected_view;[apply weak_plan|reflexivity|exact HL|exact HF]. Defined.
Definition atomic_invert G tag V R m T n k t d u (HL:derives G (model V R m T n))
  (HF:derives G (fact T n ReadA [k;unary tag t;d;u])) :
  derives G (program_at (atomic_cases tag) V R m T n (query ReadA [k;unary tag t;d;u])).
Proof. eapply selected_view;[apply atomic_plan|reflexivity|exact HL|exact HF]. Defined.
Definition weak_no_lambda G V R m T n k a b d u (HL:derives G (model V R m T n))
  (HF:derives G (fact T n WeakTarget [k;binary TLam a b;d;u])) : derives G Bot.
Proof. exact (weak_invert G TLam V R m T n k _ d u HL HF). Defined.
Definition atomic_no_lambda G V R m T n k a b d u (HL:derives G (model V R m T n))
  (HF:derives G (fact T n ReadA [k;binary TLam a b;d;u])) : derives G Bot.
Proof. exact (atomic_invert G TLam V R m T n k _ d u HL HF). Defined.
End ArithmeticNormalizedInversion.
Print Assumptions ArithmeticNormalizedInversion.weak_invert.
Print Assumptions ArithmeticNormalizedInversion.atomic_invert.
Print Assumptions ArithmeticNormalizedInversion.weak_no_lambda.
Print Assumptions ArithmeticNormalizedInversion.atomic_no_lambda.
