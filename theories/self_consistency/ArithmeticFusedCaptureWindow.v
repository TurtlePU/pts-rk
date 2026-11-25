(** A requested observation can have zero reach. A real stored lambda
    already makes its own observer positive, so the captured evaluator
    cannot use that same zero as its execution allowance. One strict
    source step can reserve the older observer's bound in the wider window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedActivation ArithmeticFusedSourceRange.
Module ArithmeticFusedCaptureWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Definition positive G O k C ann body B
 (original:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C
   (ArithmeticCheckerProgram.binary StructuralCodes.TLam ann body) B)) :
 derives G (Le (Succ Zero) (normal_bound O)).
Proof.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply transitive;[exact (ArithmeticBinaryConstructors.first_bound G StructuralCodes.TLam ann body)|].
 apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _
   [k;C;ArithmeticCheckerProgram.binary StructuralCodes.TLam ann body;B] 2 original).
Defined.
Definition exhausted G O s v k C ann body B
 (original:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C
   (ArithmeticCheckerProgram.binary StructuralCodes.TLam ann body) B))
 (empty:derives G (Eq (ArithmeticFusedFutureFrameEntries.remaining v) Zero))
 (call:ArithmeticFusedCapturedActivation.requirements G O s v):derives G Bot.
Proof.
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply right_equality;[exact empty|]. eapply transitive;[eapply positive;exact original|].
 exact (ArithmeticFusedCapturedActivation.span_bound call).
Defined.
Definition execution_credit G O e j b (paid:derives G (Le (S0.reserve e (normal_bound O) (Succ j)) b)):
 derives G (And (Le (normal_bound O) (Add (normal_bound O) e))
  (Le (S0.reserve (Add (normal_bound O) e) (normal_bound O) j) b)).
Proof. apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply S0.debit,successor_right,reflexive|exact paid]. Defined.
End ArithmeticFusedCaptureWindow.
Print Assumptions ArithmeticFusedCaptureWindow.exhausted.
Print Assumptions ArithmeticFusedCaptureWindow.execution_credit.
