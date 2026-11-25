(** A lambda at the endpoint of a substituted application forces a lambda
    at the endpoint of its function. Thus an application along the original
    normal spine inherits the function's grade bound, and its argument
    has strictly smaller grade. The same conclusion holds for the function
    of an actual earlier contraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda
 ArithmeticTypedApplication ArithmeticProjectedRawInput ArithmeticProjectedSweepTerms ArithmeticApplicationSubstitutionHeads ArithmeticApplicationHistoryGuard
 ArithmeticApplicationResidualCases ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassEffect ArithmeticParallelRoundSortAgreement
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampRequest ArithmeticMaximumFunctionality.
Module ArithmeticProjectedSpineGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation app:=(binary TApp).
Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation world:=ArithmeticParallelRoundSortAgreement.world.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ask:=ArithmeticRankStampRequest.request.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation cond:=ArithmeticHereditaryNormalSetup.conditions.
Definition rigid G M p B n k x f a t v w u F A r H I J
 (P:derives G (ready M p)) (W:val G B n k x (app f a) t) (L:val G B n k x f v) (R:val G B n k x a w)
 (T:derives G (trace M p n t r u H)) (V:derives G (trace M p n v r F I)) (U:derives G (trace M p n w r A J))
 (Z:derives G (Not (lam F))):derives G (Eq u (app F A)).
Proof.
 destruct W as [O mo ot os ob],L as [D md dt ds db],R as [E me et es eb].
 pose proof (ArithmeticParallelRoundSortAgreement.frame G M p P) as mm.
 eapply (ArithmeticApplicationHistoryGuard.application G (world M p)(world M p)(world M p) n t v w u F A r H I J);
 [exact mm|exact mm|exact mm|eapply and_left;exact T|eapply and_left;exact V|eapply and_left;exact U| |exact Z].
 exact (ArithmeticApplicationSubstitutionHeads.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ mo md me ot dt et).
Qed.
Definition exposed G p q s n r u F A k z f a (Q:derives G (frm q)) (H:derives G (cap p q s n r u F A k z f a)):derives G (lam F).
Proof. eapply (ArithmeticApplicationHistoryGuard.prefix G q n f F k);[exact Q|eapply and_left;do 3 eapply and_right;exact H|
 eapply ArithmeticParallelPassEffect.lambda_beta;eapply and_left;eapply and_right;exact H]. Qed.
Theorem propagate G M p B n k x f a t v w u F A r H I J
 (P:derives G (ready M p)) (W:val G B n k x (app f a) t) (L:val G B n k x f v) (R:val G B n k x a w)
 (T:derives G (trace M p n t r u H)) (V:derives G (trace M p n v r F I)) (U:derives G (trace M p n w r A J))
 (Z:derives G (lam u)):derives G (lam F).
Proof.
 eapply or_elim;[apply classical|apply here|apply false_elim].
 destruct W as [O mo ot os ob],L as [D md dt ds db],R as [E me et es eb].
 pose proof (ArithmeticParallelRoundSortAgreement.frame G M p P) as mm.
 assert (start:derives G (Eq t (app v w))) by (exact (ArithmeticApplicationSubstitutionHeads.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ mo md me ot dt et)).
 eapply imp_elim;[apply ArithmeticTypedApplication.not_lambda|eapply ArithmeticTypedShiftLambda.shape_equal;[|apply under;exact Z]].
 eapply (ArithmeticApplicationHistoryGuard.application _ (world M p)(world M p)(world M p) n t v w u F A r H I J);
 [apply under;exact mm|apply under;exact mm|apply under;exact mm|apply under;eapply and_left;exact T|apply under;eapply and_left;exact V|
 apply under;eapply and_left;exact U|apply under;exact start|apply here].
Qed.
Theorem grades G P n D T g C K s h b j a i gF bound F
 (M:derives G (cond P)) (N:derives G (norm P n T)) (S:derives G (sorted P n D T b j))
 (Q:derives G (ask P n D T g C K s h a i)) (V:derives G (ArithmeticMaximumFunctionality.view (Succ i) j gF))
 (H:derives G (lam F)) (I:derives G (Imp (lam F) (Le gF bound))):derives G (And (Le (Succ i) bound)(Le g bound)).
Proof.
 pose proof (imp_elim _ _ _ I H) as capF.
 apply and_intro;[eapply transitive;[eapply and_left;exact V|exact capF]|].
 eapply left_equality;[apply ArithmeticEquality.symmetry;eapply ArithmeticRankStampRequest.at_sorted;[exact M|exact N|exact S|exact Q]|].
 eapply transitive;[eapply and_left;eapply and_right;exact V|exact capF].
Qed.
End ArithmeticProjectedSpineGrades.
Print Assumptions ArithmeticProjectedSpineGrades.propagate.
Print Assumptions ArithmeticProjectedSpineGrades.grades.
