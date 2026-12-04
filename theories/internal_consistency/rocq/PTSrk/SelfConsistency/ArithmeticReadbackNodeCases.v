(** Shared literal clause metadata for annotated products, lambdas and
    applications. The only differences are the first child relation and the
    binder increment, both matching the existing weak-readback definitions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax.
Module ArithmeticReadbackNodeCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax.
Definition normal q:=match q with LamNode=>true|_=>false end.
Definition first_normal q:=match q with AppNode=>false|_=>true end.
Definition certificate_tag q:=match q with LamNode=>CAbstraction|PiNode=>TPi|AppNode=>TApp end.
Definition clause q:=match q with LamNode=>read_lambda|PiNode=>read_product|AppNode=>read_application end.
Definition arguments q:=[Var 0;binary (tag q) (Var 1) (Var 2);
  binary (certificate_tag q) (Var 3) (Var 4);binary (tag q) (Var 5) (Var 6)].
Lemma local_size q : local_count (body (clause q))=7.
Proof. destruct q;reflexivity. Qed.
Lemma head_exact q : head (body (clause q))=query (op (normal q)) (arguments q).
Proof. destruct q;reflexivity. Qed.
Definition first_premise G q R m T n t (HC:derives G (matrix (clause q) R m T n t)) :
  derives G (fact (up 7 T) (up 7 n) (slot (op (first_normal q))) [Var 0;Var 1;Var 3;Var 5]).
Proof. destruct q;
  lazymatch type of HC with derives _ (matrix ?r _ _ _ _ _) =>
    lazymatch goal with |-derives _ (fact _ _ ?o ?args) =>
      exact (recursive_premise G r R m T n t 0 o args ltac:(cbn;lia) eq_refl HC)
    end
  end. Defined.
Definition second_premise G q R m T n t (HC:derives G (matrix (clause q) R m T n t)) :
  derives G (fact (up 7 T) (up 7 n) (slot ReadN) [next q (Var 0);Var 2;Var 4;Var 6]).
Proof. destruct q;
  lazymatch type of HC with derives _ (matrix ?r _ _ _ _ _) =>
    lazymatch goal with |-derives _ (fact _ _ ?o ?args) =>
      exact (recursive_premise G r R m T n t 1 o args ltac:(cbn;lia) eq_refl HC)
    end
  end. Defined.
End ArithmeticReadbackNodeCases.
Print Assumptions ArithmeticReadbackNodeCases.first_premise.
Print Assumptions ArithmeticReadbackNodeCases.second_premise.
