(** The beta rule supplies two literal source substitutions. The application
    and application-equality rules supply their literal classifier substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticSourceSubstitutionRawReadback ArithmeticHereditaryNormalSetup ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationInputs
 ArithmeticTypedSourcePackets ArithmeticTypedSourceImages ArithmeticSourceBetaChildren ArithmeticSourceBinderDomain ArithmeticTypedSourceBetaDispatch
 ArithmeticSourceEqualityPackets ArithmeticSourceLocations ArithmeticSourceTreeInduction ArithmeticSourceStageConstruction.
Module ArithmeticSourceSubstitutionReadbackInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticSourceSubstitutionRawReadback.raw.
Local Abbreviation point:=ArithmeticSourceEqualityPackets.left_point.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition fields (e:fs) n x X t T s b d i:=nth i [e 0;e 1;Zero;Zero;n;x;X;t;T;s;Zero;b;d] Zero.
Definition left_read G P n D t A w (H:derives G (point P n D t A w)):derives G (read P n t (w 5) (w 7)).
Proof. exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ H))). Defined.
Definition beta_rows G e P d (p wa wc wt wx:fs) (M:derives G (conditions P)) (MO:ArithmeticSourceTreeInduction.certificate G e)
 (R:derives G (ArithmeticSourceBetaChildren.raw e d p))
 (C:derives G (ArithmeticTypedSourceBetaDispatch.cod P (ArithmeticSourceBetaChildren.params p) wa wc))
 (T:derives G (ArithmeticTypedSourceBetaDispatch.body P (ArithmeticSourceBetaChildren.params p) wa wt))
 (X:derives G (ArithmeticTypedSourceBetaDispatch.argument P (ArithmeticSourceBetaChildren.params p) wx)):
 derives G (And (raw P (fields e (p 2)(p 17)(wx 7)(p 9)(wt 7)(p 19)(wt 5)(wx 5)))
 (raw P (fields e (p 2)(p 17)(wx 7)(p 7)(wc 7)(p 18)(wc 5)(wx 5)))).
Proof.
 apply and_intro;unfold raw;apply and_intro;[exact M| |exact M|];apply and_intro;[exact MO| |exact MO|];
 apply and_intro;[get R| |get R|];apply and_intro;
 first [exact (left_read _ _ _ _ _ _ _ T)|exact (left_read _ _ _ _ _ _ _ C)|exact (left_read _ _ _ _ _ _ _ X)].
Defined.
Definition application_row G (e:fs) P (p w:fs) mode s (M:derives G (conditions P)) (MO:ArithmeticSourceTreeInduction.certificate G e)
 (R:derives G (fact (e 1) (Succ(e 0)) Substitute [Zero;p 4;p 7;s])) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p mode w)):
 derives G (raw P (fields e (p 0)(p 4)(w 2)(p 7)(w 11)s(w 13)(w 5))).
Proof.
 pose proof (and_left _ _ _ D) as children;pose proof (and_left _ _ _ (and_right _ _ _ children)) as C.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ children)))) as X.
 apply and_intro;[exact M|apply and_intro;[exact MO|apply and_intro;[exact R|apply and_intro;[exact C|eapply and_left;exact X]]]].
Defined.
End ArithmeticSourceSubstitutionReadbackInputs.
Print Assumptions ArithmeticSourceSubstitutionReadbackInputs.beta_rows.
Print Assumptions ArithmeticSourceSubstitutionReadbackInputs.application_row.
