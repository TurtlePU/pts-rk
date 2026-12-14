(** Congruence for a neutral normalized function, using the same
    selected codomain for both original applications. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax
 ArithmeticTypedSourcePackets ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceBinderPackets
 ArithmeticTypedSourceImages ArithmeticTypedSourceNeutralWorker ArithmeticTypedSourceNeutralRule
 ArithmeticTypedSourceApplicationReadback ArithmeticTypedSourceApplicationClosure
 ArithmeticTypedSourceEqualityReadback ArithmeticSourceEqualityPackets
 ArithmeticTypedApplication ArithmeticWorkerTransportNeutral.
Module ArithmeticTypedSourceNeutralEquality.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module N:=ArithmeticTypedSourceNeutralRule.ArithmeticTypedSourceNeutralRule.
Module W:=ArithmeticTypedSourceNeutralWorker.ArithmeticTypedSourceNeutralWorker.
Module H:=ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral.
Module A:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module C:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module R:=ArithmeticTypedSourceEqualityReadback.ArithmeticTypedSourceEqualityReadback.
Theorem congruence G mode P Q W0 R0 n D f u A0 Cc i j x df fi du ui z dom cod m w a av b bv s rank M q f2 u2 df2 du2
 (H0:derives G (N.input mode P Q W0 R0 n D f u A0 Cc i j x df fi du ui z dom cod m w a av b bv s rank M))
 (WORK:derives G (W.result P M q n D cod x b))
 (RF:derives G (read P n f2 df2 (H.head_term mode i j))) (RU:derives G (read P n u2 du2 x))
 (CR:derives G (C.allowance P Q f2 u2)):
 derives G (E.equality Q n D (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 pose proof (N.application G mode P Q W0 R0 n D f u A0 Cc i j x df fi du ui z dom cod m w a av b bv s rank M q H0 WORK) as LEFT.
 pose proof (and_left _ _ _ H0) as MP.
 pose proof (and_right _ _ _ H0) as H1;pose proof (and_left _ _ _ H1) as MQ.
 do 4 (apply and_right in H1);pose proof (and_left _ _ _ H1) as IM.
 apply and_right in H1;pose proof (and_left _ _ _ H1) as CA.
 do 8 (apply and_right in H1);pose proof (and_left _ _ _ H1) as AQ.
 pose proof (ArithmeticTypedApplication.neutral_worker G P mode rank n i j x MP AQ) as AP.
 pose proof (and_right _ _ _ (and_right _ _ _ IM)) as X2.
 pose proof (and_left _ _ _ X2) as HF;pose proof (and_left _ _ _ (and_right _ _ _ X2)) as HU.
 eapply (R.same_output G Q n D (binary TApp f u) (binary TApp f2 u2) s (N.app mode i j x));[exact MQ|exact LEFT| |].
 - eapply A.application;[exact MP|exact CA|exact (I.reading _ _ _ _ _ _ _ _ _ HF)|exact (I.reading _ _ _ _ _ _ _ _ _ HU)|exact AP].
 - eapply A.application;[exact MP|exact CR|exact RF|exact RU|exact AP].
Qed.
End ArithmeticTypedSourceNeutralEquality.
Print Assumptions ArithmeticTypedSourceNeutralEquality.congruence.
