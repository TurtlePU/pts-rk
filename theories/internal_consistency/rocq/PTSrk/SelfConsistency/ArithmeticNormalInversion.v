(** Exact constructor views of atomic normal forms in the auxiliary
    finite relation. In particular an atomic normal form cannot be a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticRelativeHornActions ArithmeticRelativeArgumentPruning
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion.
Module ArithmeticNormalInversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion.
Definition atomic_cases tag:=match tag with
| TSort=>[normal_sort]
| TVar=>[normal_variable]
| TPi=>[normal_product]
| TApp=>[normal_application]
| _=>[] end.
Definition atomic_plan tag : plan (slot AtomicNormal) 1 tag (selected AtomicNormal) (atomic_cases tag).
Proof. destruct tag;unfold selected,atomic_cases;build_plan. Defined.
Definition atomic_invert G tag V R m T h n t (HM:derives G (model V R m T h))
  (HF:derives G (fact T h AtomicNormal [n;unary tag t])) :
  derives G (program_at (atomic_cases tag) V R m T h (query AtomicNormal [n;unary tag t])).
Proof. eapply selected_view;[apply atomic_plan|reflexivity|exact HM|exact HF]. Defined.
Definition atomic_no_lambda G V R m T h n a b (HM:derives G (model V R m T h))
  (HF:derives G (fact T h AtomicNormal [n;binary TLam a b])) : derives G Bot.
Proof. exact (atomic_invert G TLam V R m T h n _ HM HF). Defined.
End ArithmeticNormalInversion.
Print Assumptions ArithmeticNormalInversion.atomic_invert.
Print Assumptions ArithmeticNormalInversion.atomic_no_lambda.
