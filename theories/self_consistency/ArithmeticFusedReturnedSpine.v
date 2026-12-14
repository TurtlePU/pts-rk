(** Follow a function returned by the lower worker using the source typing
    judgment and its classifier formation. All lower computations are
    constructed in the existing frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironment ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameRules ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroTotality ArithmeticJointApplicationAssembly
 ArithmeticFusedBinderAssembly ArithmeticFusedReturnedClassifier ArithmeticFusedReturnedOrigin ArithmeticFusedReturnedDescent.
Module ArithmeticFusedReturnedSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation nn:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation origin:=ArithmeticFusedReturnedOrigin.origin.
Section Original.
Variables (G:list formula) (O S:parameters) (w v:nat->term) (k C t T c j a b X Z:term).
Let F:=layout O S w. Let N:=terminal F. Let Q:=destination F.
Hypothesis H:ArithmeticFusedReturnedOrigin.frame G O S w v k C.
Let M:=ArithmeticFusedReturnedOrigin.models H.
Hypothesis TY:derives G (typing O k C t T).
Hypothesis NO:derives G (nn O k t).
Hypothesis ST:derives G (typing O k C T (sort c)).
Hypothesis NC:derives G (grd O c j).
Hypothesis RT:derives G (replaced N Zero (v 12)(v 14) t (lam a b)).
Hypothesis RC:derives G (replaced N Zero (v 12)(v 14) T (pi X Z)).
Theorem follow:derives G (origin O Q k C (v 12)(v 13) t T j X Z).
Proof.
 pose (work:=fun t0 T0=>ArithmeticFusedZeroTotality.total G O S w M (ArithmeticFusedReturnedOrigin.supply H) v k C t0 T0 (ArithmeticFusedReturnedOrigin.bounded H)).
 pose (st:=ArithmeticFusedReturnedOrigin.current H).
 pose proof (work _ _ TY (ArithmeticFusedZeroInitialFrame.normalized G O S w M k t NO) st) as evt.
 pose proof (work _ _ ST (ArithmeticFusedZeroStructuralInputs.normal_classifier G F t k C T M TY) st) as evc.
 assert (hi:derives G (typing Q k C T (sort c))).
 { eapply (ArithmeticJointApplicationAssembly.normal_fact G O Q ArithmeticNormalizedProgram.Typing [k;C;T;sort c]);
   [exact (M origin_model)|exact (M destination_model)|eapply ArithmeticOrderDeductions.transitive;[exact (M source_syntax)|exact (M terminal_syntax)]|
   eapply ArithmeticOrderDeductions.transitive;[exact (M source_normal)|exact (M terminal_normal)]|exact ST]. }
 pose proof (ArithmeticFusedZeroFrameRules.target G F Natural [c;j] M NC) as hn.
 pose proof (ArithmeticFusedReturnedDescent.zero_origin G (classes F) N Q (width F) k C (v 12)(v 13)(v 14) t T c j a b (pi X Z)
 (M class_model)(M terminal_model)(M destination_model)(M class_syntax)(M class_normal) hi hn RT RC evt evc) as head.
 eapply (ArithmeticFusedReturnedOrigin.headed _ _ _ _ _ _ _ _ _ _ _ _ H TY NO);[eapply ArithmeticTypedEnvironment.class_intro;[exact NC|apply ArithmeticOrderDeductions.reflexive|exact ST]|exact head|exact RC].
Qed.
End Original.
End ArithmeticFusedReturnedSpine.
Print Assumptions ArithmeticFusedReturnedSpine.follow.
