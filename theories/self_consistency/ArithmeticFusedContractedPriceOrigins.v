(** Source term fields and the original rule's own destination reserve, at
    the actual greedy digit selected by the application or beta rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticHereditaryNormalSetup
 ArithmeticFusedContractedPriceCoordinates ArithmeticGuardedSourceReserve ArithmeticSourceBinderOffsets ArithmeticSourceBetaLeafCases
 ArithmeticSourceBetaCommonRoom ArithmeticProjectedSourceReserve ArithmeticSourceLocations ArithmeticSourceApplicationObservations
 ArithmeticSourceApplicationSelection ArithmeticTypedSourceReadbackWindow ArithmeticTypedModelSyntax ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBoundedSupport.
Module ArithmeticFusedContractedPriceOrigins.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation source:=ArithmeticFusedContractedPriceCoordinates.source. Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition result k P Q n D A U v:=And (source P n D A U v)(And (Le (tower k v)(syntax_bound Q))(Le (tower k v)(normal_bound Q))).
Lemma result_ren k P Q n D A U v f:rename_formula f (result k P Q n D A U v)=
 result k (rename_parameters f P)(rename_parameters f Q)(rename_term f n)(rename_term f D)(rename_term f A)(rename_term f U)(rename_term f v).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticFusedContractedPriceCoordinates.source_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition fields G P n D A U a av v (arg:derives G (ArithmeticSourceBinderOffsets.input P n D U A a av))
 (bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v)):derives G (source P n D A U v).
Proof.
 pose (ty:=and_left _ _ _ (and_left _ _ _ arg)).
 pose (bounds:=fun i=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [n;D;U;A] i ty) bn).
 unfold source;repeat apply and_intro;[exact bs|exact bn|exact (bounds 0)|exact (bounds 1)|exact (bounds 3)|exact (bounds 2)].
Defined.
Definition beta k (within:384+k<=16384) G e a b c r d i j w p wa wc wt wx v q l h u z
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i j w p wa wc wt wx v q l h u z):
 derives G (result k (at_model w)(at_model b)(p 2)(p 3)(wa 7)(wx 7)v).
Proof.
 pose (room:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 apply and_intro;[eapply fields;[exact (ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)|
 exact (ArithmeticSourceBetaCommonRoom.syntax_paid _ _ _ _ _ _ room)|exact (ArithmeticSourceBetaCommonRoom.normal_paid _ _ _ _ _ _ room)]|
 exact (ArithmeticGuardedSourceReserve.beta_price k within _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)].
Defined.
Definition application k (within:384+k<=16384) G b e mid stop r d h C p w s mode v q j l u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j l u z):
 derives G (result k (at_model mid)(at_model stop)(p 0)(p 1)(w 10)(w 2)v).
Proof.
 pose (arg:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [base child digit frame su co].
 pose (window:=ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) base child).
 destruct base as [ce seg fund en rest rule sb gr old]. pose (m:=ArithmeticSourceApplicationSelection.input _ _ _ fund).
 pose (scales:=ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg fund en window digit).
 apply and_intro;[eapply fields;[exact arg|field scales|field scales]|].
 pose (high:=ArithmeticGuardedSourceReserve.application G (78+k) ltac:(lia) b e mid stop r d h C p (Succ (w 15)) rule seg fund en rest
 ltac:(eapply and_left;eapply ArithmeticTypedSourceGradeCertificate.product;[exact m|apply ArithmeticTypedSourceBoundedSupport.same_context;exact m|exact child|exact gr])).
 pose (pay:=ArithmeticProjectedSourceReserve.price k (78+k) ltac:(lia) _ _ _ _ _ _ seg en high digit).
 apply and_intro;eapply transitive;[exact pay|apply ArithmeticTypedModelSyntax.syntax_cover|exact pay|apply ArithmeticTypedModelSyntax.normal_cover].
Defined.
End ArithmeticFusedContractedPriceOrigins.
Print Assumptions ArithmeticFusedContractedPriceOrigins.beta.
Print Assumptions ArithmeticFusedContractedPriceOrigins.application.
