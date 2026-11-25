(** At an application, agreement of the rank-one operand computations
    determines which two values the accepted rank-two replacement uses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyZeroSyntax ArithmeticRawReplacementProgram ArithmeticFactTransport
 ArithmeticLambdaWorkerProfile ArithmeticFusedOuterPassSyntax ArithmeticFusedOuterPassViews ArithmeticFusedOuterPassOperands
 ArithmeticWorkerGradeAgreement ArithmeticGuardedRankTwoApplication.
Module ArithmeticGuardedRankTwoReplacement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Local Abbreviation two:=(Succ(Succ Zero)). Local Abbreviation one:=(Succ Zero). Local Abbreviation ready:=ArithmeticFusedOuterPassViews.ready.
Local Abbreviation app:=(binary TApp). Local Abbreviation replaced:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation prefix:=ArithmeticGuardedRankTwoApplication.suffix.
Definition operand G M n E t f g (m:derives G (conditions M))(low:derives G (replaced M one n E t f))(high:derives G (replaced M two n E t g)):
 derives G (Eq g f).
Proof. eapply (ArithmeticWorkerGradeAgreement.agree G M M ArithmeticWorkerGradeAgreement.replacement two one (fun i=>nth i [n;E;t] Zero));assumption. Defined.
Definition history G S n E f u l r v x z k (m:derives G (ready S))(e:derives G (env S n E))
 (w:derives G (replaced (checker S) two n E (app f u) v))(wf:derives G (worker S n E f l))(wu:derives G (worker S n E u r))
 (raw0:derives G (raw S n E (app f u) x))(h:derives G (prefix S n x z (Succ(Succ k)))):derives G (Eq z v).
Proof.
 eapply (ArithmeticFusedOuterPassOperands.images G (checker S) two n E f u v);[eapply and_left;exact m|exact w|].
 intros J g a b move ap left right.
 pose proof (move _ m) as jm;rewrite ArithmeticFusedOuterPassViews.ready_ren in jm.
 pose proof (move _ wf) as lf;unfold worker in lf;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in lf.
 pose proof (move _ wu) as ru;unfold worker in ru;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in ru.
 pose (mm:=and_left _ _ _ jm);pose (el:=operand _ _ _ _ _ _ _ mm lf left);pose (er:=operand _ _ _ _ _ _ _ mm ru right).
 pose proof (move _ e) as ee;unfold env in ee;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in ee.
 pose proof (move _ raw0) as raw1;unfold raw,ArithmeticWorkerBodyZeroSyntax.raw in raw1;rewrite ArithmeticRawReplacementProgram.fact_rename in raw1;cbn [map] in raw1;rewrite ArithmeticBinaryConstructors.binary_rename in raw1.
 pose proof (move _ h) as h1;rewrite ArithmeticGuardedRankTwoApplication.suffix_ren in h1.
 eapply (ArithmeticGuardedRankTwoApplication.history J (ren g S));[|exact raw1|exact h1].
 apply and_intro;[exact jm|apply and_intro;[exact ee|apply and_intro;[exact lf|apply and_intro;[exact ru|]]]].
 eapply ArithmeticFactTransport.transport;[|exact ap].
 repeat first [split|exact tt|exact el|exact er|apply eq_reflexivity].
Defined.
End ArithmeticGuardedRankTwoReplacement.
Print Assumptions ArithmeticGuardedRankTwoReplacement.history.
