(** Initialize the exact domain cap on the two literal source substitutions.
    The classifier branch has grade zero. The subject branch keeps the
    codomain's actual sort value in its root entry. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedContractumInitialization ArithmeticTypedContractumStamps ArithmeticContractumStampStore ArithmeticTypedContractumScope ArithmeticRankStampWitness
 ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceBetaDispatch
 ArithmeticTypedSourceProductTyping ArithmeticNormalViews ArithmeticBinaryConstructors ArithmeticNormalInversion ArithmeticNormalConstructors ArithmeticTypedLambdaBody.
Module ArithmeticSourceContractumGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation fs:=(nat->term).
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation classifier:=ArithmeticTypedContractumStamps.classifier.
Local Abbreviation image_type:=ArithmeticTypedSourceImages.typed.
Local Abbreviation image_normal:=ArithmeticTypedSourceImages.normal_value.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Definition fields (n D A z a x t T c v y W R:term) (i:nat):=nth i [n;D;A;z;a;x;t;T;c;v;y;a;W;R] Zero.
Definition stamp P W k n y g:=let V:=ArithmeticTypedContractumScope.target P W in
 ArithmeticTypedContractumInitialization.certified (ArithmeticContractumStampStore.ceiling (ArithmeticRankStampWitness.carrier P) V k) V k n y g.
Lemma stamp_ren P W k n y g f:rename_formula f (stamp P W k n y g)=stamp (rename_parameters f P) (rename_term f W) (rename_term f k)
 (rename_term f n) (rename_term f y) (rename_term f g).
Proof. unfold stamp;rewrite ArithmeticTypedContractumInitialization.certified_ren,ArithmeticContractumStampStore.ceiling_ren,ArithmeticTypedContractumScope.target_ren;reflexivity. Qed.
Definition from_children G P n D A z a x t T c v y W R (M:derives G (conditions P))
 (NA:derives G (normal P n A)) (SA:derives G (sorted P n D A z a)) (NX:derives G (normal P n x)) (TX:derives G (typing P n D x A))
 (NT:derives G (normal P (Succ n) t)) (TT:derives G (typing P (Succ n) (Ext D A) t T))
 (C:derives G (classifier P (Succ n) (Ext D A) T c v)) (MR:derives G (raw W R (Succ W))) (S:derives G (fact R (Succ W) Substitute [Zero;x;t;y])):
 derives G (stamp P W a n y v).
Proof. eapply (ArithmeticTypedContractumInitialization.construct _ P (fields n D A z a x t T c v y W R));[exact M|].
 unfold ArithmeticTypedContractumStamps.window;repeat first [assumption|apply and_intro|apply reflexive].
Qed.
Theorem beta G (subject:bool) P (p wa wc wt wx:fs) W R y (M:derives G (conditions P))
 (A:derives G (number P (p 6) (p 7))) (B:derives G (number P (p 8) (p 9)))
 (DA:derives G (ArithmeticTypedSourceBetaDispatch.domain P p wa)) (DC:derives G (ArithmeticTypedSourceBetaDispatch.cod P p wa wc))
 (DT:derives G (ArithmeticTypedSourceBetaDispatch.body P p wa wt)) (DX:derives G (ArithmeticTypedSourceBetaDispatch.argument P p wx))
 (MR:derives G (raw W R (Succ W))) (S:derives G (fact R (Succ W) Substitute [Zero;wx 7;if subject then wt 7 else wc 7;y])):
 derives G (stamp P W (p 7) (p 0) y (if subject then p 9 else Zero)).
Proof.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort _ P (p 0) (p 1) (p 2) (p 6) wa M DA) as ia.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort _ P (Succ (p 0)) (Ext (p 1) (wa 7)) (p 3) (p 8) wc M DC) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M DX ia) as ix.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M DT ic) as it.
 assert (ds:derives G (sorted P (p 0) (p 1) (wa 7) (p 6) (p 7))) by (apply and_intro;[eapply image_type;exact ia|exact A]).
 destruct subject;[eapply (from_children _ P (p 0) (p 1) (wa 7) (p 6) (p 7) (wx 7) (wt 7) (wc 7) (p 8) (p 9) y W R)|
 eapply (from_children _ P (p 0) (p 1) (wa 7) (p 6) (p 7) (wx 7) (wc 7) (Sort (p 8)) (p 8) Zero y W R)];
 first [exact M|exact ds|eapply image_normal;first [exact ia|exact ix|exact it|exact ic]|eapply image_type;first [exact ix|exact it|exact ic]|
 apply or_left,and_intro;[eapply image_type;exact ic|exact B]|apply or_right,and_intro;apply eq_reflexivity|exact MR|exact S].
Qed.
Theorem application_type G P (p w:fs) q W R y (M:derives G (conditions P)) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (MR:derives G (raw W R (Succ W))) (S:derives G (fact R (Succ W) Substitute [Zero;w 2;w 11;y])):derives G (stamp P W (w 15) (p 0) y Zero).
Proof.
 pose proof (and_left _ _ _ D) as c;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ c)))) as g.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ c)))) as x.
 eapply (from_children _ P (p 0) (p 1) (w 10) (w 14) (w 15) (w 2) (w 11) (Sort (w 16)) (w 16) Zero y W R);
 first [exact M|get g|apply and_intro;get g|eapply image_normal;exact x|eapply image_type;exact x|
 apply or_right,and_intro;apply eq_reflexivity|exact MR|exact S].
Qed.
Theorem application_body G P (p w:fs) W R y (M:derives G (conditions P)) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p None w))
 (MR:derives G (raw W R (Succ W))) (S:derives G (fact R (Succ W) Substitute [Zero;w 2;w 1;y])):derives G (stamp P W (w 15) (p 0) y (w 17)).
Proof.
 pose proof (and_left _ _ _ D) as c;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ c)))) as g.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ c)))) as x.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ c))) as f;pose proof (normal_model _ _ M) as m.
 pose proof (ArithmeticNormalViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ (p 0) (w 0) (w 1) m (image_normal _ _ _ _ _ _ _ _ _ f)) as h.
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ (p 0) (p 1) (w 0) (w 1) (w 10) (w 11) m (and_left _ _ _ h) (image_type _ _ _ _ _ _ _ _ _ f)) as b.
 eapply (from_children _ P (p 0) (p 1) (w 10) (w 14) (w 15) (w 2) (w 1) (w 11) (w 16) (w 17) y W R);
 first [exact M|get g|apply and_intro;get g|eapply image_normal;exact x|eapply image_type;exact x|get h|get b|
 apply or_left,and_intro;get g|exact MR|exact S].
Qed.
End ArithmeticSourceContractumGrades.
Print Assumptions ArithmeticSourceContractumGrades.beta.
Print Assumptions ArithmeticSourceContractumGrades.application_type.
Print Assumptions ArithmeticSourceContractumGrades.application_body.
