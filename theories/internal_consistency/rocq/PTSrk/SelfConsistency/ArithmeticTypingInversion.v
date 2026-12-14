(** Exact source-constructor inversion for auxiliary typing. The original
    source relation is untouched; all local and external guards remain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticRelativeHornActions ArithmeticRelativeArgumentPruning
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion.
Module ArithmeticTypingInversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion.
Definition typing_cases tag:=match tag with
| TSort=>[typing_sort]
| TVar=>[typing_variable]
| TPi=>[typing_product]
| TLam=>[typing_lambda]
| TApp=>[typing_application]
| _=>[] end.
Definition typing_plan tag : plan (slot Typing) 2 tag (selected Typing) (typing_cases tag).
Proof. destruct tag;unfold selected,typing_cases;build_plan. Defined.
Definition typing_invert G tag V R m T n k D t A (HL:derives G (model V R m T n))
  (HF:derives G (fact T n Typing [k;D;unary tag t;A])) :
  derives G (program_at (typing_cases tag) V R m T n (query Typing [k;D;unary tag t;A])).
Proof. eapply selected_view;[apply typing_plan|reflexivity|exact HL|exact HF]. Defined.
End ArithmeticTypingInversion.
Print Assumptions ArithmeticTypingInversion.typing_plan.
Print Assumptions ArithmeticTypingInversion.typing_invert.
