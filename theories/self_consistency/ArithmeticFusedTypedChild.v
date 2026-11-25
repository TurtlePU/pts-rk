(** Use one actual typing-premise invariant at arbitrary admissible target
    coordinates. Their bounds follow from the existing Wf and environment
    guards, so a hidden classifier need not be a smaller subject. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypedReplacementSyntax
 ArithmeticFusedWorkerRow ArithmeticFusedTypingInvariant ArithmeticFusedTypingClosure.
Module ArithmeticFusedTypedChild.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation spec:=ArithmeticFusedTypingInvariant.spec.
Local Abbreviation radius:=ArithmeticFusedWorkerRow.radius.
Local Abbreviation data:=ArithmeticFusedWorkerRow.data.
Local Abbreviation room:=ArithmeticFusedWorkerRow.room.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation point:=ArithmeticFusedWorkerRow.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation result:=ArithmeticTypedReplacementSyntax.result.

Theorem select G P N J B r k C t A n D E L
 (IH:derives G (spec P N J B r k C t A))
 (BD:derives G (data J t A L)) (HR:derives G (room N B r n D E t A))
 (HT:derives G (ty P k C t A)) (HN:derives G (nf P k t))
 (WD:derives G (wf N n D)) (HE:derives G (env P N N L r k C n D E)):
 derives G (result P N B (worker_bound N)(worker_table N) r k C n D E t A).
Proof.
 assert (W:forall i,derives G (Le (nth i [n;D] Zero) (radius P N J))).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D] i WD)|].
   unfold radius;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. }
 assert (Z:derives G (Le E (radius P N J))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _
   (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 (and_left _ _ _ HE))|].
   unfold radius;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]. }
 assert (D0:derives G (Le L (radius P N J))).
 { eapply transitive;[eapply and_left;exact BD|unfold radius;do 2 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left]. }
 assert (bounds:forall i,i<4->derives G (Le (nth i [n;D;E;L] Zero) (radius P N J))).
 { intros [|[|[|[|i]]]] Hi;try lia;first [exact (W 0)|exact (W 1)|exact Z|exact D0]. }
 pose proof (ArithmeticFusedTypingClosure.apply_spec G P N J B r k C t A n D E L IH bounds) as H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H BD) HR) HT) HN) WD) HE).
Qed.

Theorem at_point G P N J B r k C t A n D E L (IH:derives G (spec P N J B r k C t A)):
 derives G (point P N J B r k C n D E t A L).
Proof.
 unfold ArithmeticFusedWorkerRow.point;do 6 apply imp_intro.
 eapply select;[do 6 apply under;exact IH|do 5 apply under;apply here|do 4 apply under;apply here|
 do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
End ArithmeticFusedTypedChild.
Print Assumptions ArithmeticFusedTypedChild.select.
Print Assumptions ArithmeticFusedTypedChild.at_point.
