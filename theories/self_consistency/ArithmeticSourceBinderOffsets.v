(** The literal beta and application selections each initialize one fixed
    offset family at the argument and its actual normalized classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticSelectedDeclarationTransport ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderBudget ArithmeticProjectedBinderHeight ArithmeticProjectedBinderWeakening
 ArithmeticProjectedSourceReserve ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBinderTrip
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticSourceStageUse ArithmeticSourceApplicationObservations
 ArithmeticSourceApplicationSelection ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceReadbackWindow ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses
 ArithmeticArgumentPruning ArithmeticNormalizedProgram.
Module ArithmeticSourceBinderOffsets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation ti:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation nf:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(HereditaryNormalParameters (ArithmeticTypingOffsetParameters.out_bound F)(ArithmeticTypingOffsetParameters.out_aux_bound F) Zero Zero
 (ArithmeticTypingOffsetParameters.out_original F)(ArithmeticTypingOffsetParameters.out_aux F) Zero Zero).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation base:=ArithmeticProjectedBinderBudget.base.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation val:=ArithmeticProjectedBinderOffsets.value.
Local Abbreviation orig:=ArithmeticProjectedBinderOffsets.origin.
Local Abbreviation beta_obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app_obs:=ArithmeticSourceApplicationObservations.observations.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition input P n D x A g gv:=And (typed P n D x A) (And (typed P n D A (srt g))(raw P Natural [g;gv])).
Lemma input_ren P n D x A g gv f:rename_formula f (input P n D x A g gv)=input (rename_parameters f P)(rn f n)(rn f D)(rn f x)(rn f A)(rn f g)(rn f gv).
Proof. unfold input;cbn [rename_formula];rewrite !ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename,fact_rename;reflexivity. Qed.
Definition started F P Q v n D x A g gv:=And (alloc F v)(And (inc P (src F))(And (inc (dst F) Q)
 (And (orig F n D x A g gv)(val F n D x A Zero D x A)))).
Definition supplies G P Q v n D x A g gv:=forall X,
 (forall J f F,ext G J f->derives J (started F (rename_parameters f P)(rename_parameters f Q)(rn f v)(rn f n)(rn f D)(rn f x)(rn f A)(rn f g)(rn f gv))->derives J (rename_formula f X))->derives G X.
Definition limits P Q v:=And (conditions P)(And (conditions Q)(And (Le (syntax_bound P) v)(And (Le (normal_bound P) v)
 (And (Le (it 1119 v)(syntax_bound Q))(Le (it 1119 v)(normal_bound Q)))))).
Lemma limits_ren P Q v f:rename_formula f (limits P Q v)=limits (rename_parameters f P)(rename_parameters f Q)(rn f v).
Proof. unfold limits;cbn [rename_formula];rewrite !conditions_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition initialize G F P Q v n D x A g gv (F0:derives G (alloc F v)) (L:derives G (limits P Q v)) (H:derives G (input P n D x A g gv)):
 derives G (started F P Q v n D x A g gv).
Proof.
 pose proof (and_left _ _ _ F0) as mf;pose proof (and_left _ _ _ (and_right _ _ _ F0)) as bs.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F0))) as pay;rewrite ArithmeticProjectedBinderHeight.price_exact in pay.
 assert (I:derives G (inc P (src F))).
 { apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;get L|apply and_intro].
   - apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ mf)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mf)].
   - apply and_intro;eapply transitive;[|exact bs| |exact bs];eapply transitive;[get L|apply ArithmeticTermTowerBounds.increasing|get L|apply ArithmeticTermTowerBounds.increasing]. }
 assert (O:derives G (inc (dst F) Q)).
 { apply and_intro;[apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original _ _ mf)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ mf)]|apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;get L|]].
   apply and_intro;eapply transitive;[eapply transitive;[exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ mf)|exact pay]|get L|exact pay|get L]. }
 assert (T:derives G (orig F n D x A g gv)).
 { pose proof (and_left _ _ _ H) as tx;pose proof (and_left _ _ _ (and_right _ _ _ H)) as ta.
   apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]].
   - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ tx)).
   - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ tx)).
   - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ti _ I (and_left _ _ _ ta)).
   - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I (and_right _ _ _ ta)).
   - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get H. }
 apply and_intro;[exact F0|apply and_intro;[exact I|apply and_intro;[exact O|apply and_intro;[exact T|exact (ArithmeticProjectedBinderOffsets.initial _ _ _ _ _ _ _ _ mf T)]]]].
Qed.
Definition supply G P Q v n D x A g gv (L:derives G (limits P Q v))(H:derives G (input P n D x A g gv)):supplies G P Q v n D x A g gv.
Proof.
 intros X use;eapply (ArithmeticProjectedBinderBudget.construct G v);intros J f F m alloc0.
 eapply (use J f F m);eapply initialize;[exact alloc0|pose proof (m _ L) as ll;rewrite limits_ren in ll;exact ll|pose proof (m _ H) as hh;rewrite input_ren in hh;exact hh].
Qed.
Definition beta_input G e a b c r d i k w p wa wc wt wx v q j h u z (O:beta_obs G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G (input (at_model w) (p 2)(p 3)(wx 7)(wa 7)(p 11)(p 12)).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room.
 destruct room as [M mq I sp np _ _ _ _].
 destruct O as [[tr o bg rr da dc dt dx] guard digit fr subj ty].
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G (at_model w) (p 2)(p 3)(p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dx ia) as ix.
 apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]].
 - eapply ArithmeticTypedSourceImages.typed;exact ix.
 - eapply ArithmeticTypedSourceImages.normal_value;exact ix.
 - eapply ArithmeticTypedSourceImages.typed;exact ia.
 - eapply ArithmeticTypedSourceImages.normal_value;exact ia.
 - eapply (ArithmeticSourceStageUse.original G e w);[get bg|exact (ArithmeticSourceBinderTrip.body_paid tr)|get bg].
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z (O:beta_obs G e a b c r d i k w p wa wc wt wx v q j h u z):
 supplies G (at_model w)(at_model b) v (p 2)(p 3)(wx 7)(wa 7)(p 11)(p 12).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room.
 pose proof (ArithmeticProjectedSourceReserve.beta 1119 ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as paid.
 destruct room as [M mq I sp np _ _ _ _];apply supply;[apply and_intro;[exact M|apply and_intro;[exact mq|apply and_intro;[exact sp|apply and_intro;assumption]]]|].
 exact (beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
Qed.
Definition application_input G b e mid stop r d h C p w s mode v q j k u z (O:app_obs G b e mid stop r d h C p w s mode v q j k u z):
 derives G (input (at_model mid) (p 0)(p 1)(w 2)(w 10)(w 14)(w 15)).
Proof.
 destruct O as [B D V F H Z].
 pose proof (and_left _ _ _ D) as child;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as dx.
   pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as types.
   apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|]].
 - eapply ArithmeticTypedSourceImages.typed;exact dx.
 - eapply ArithmeticTypedSourceImages.normal_value;exact dx.
 - get types.
 - get types.
 - get types.
Qed.
Theorem application G b e mid stop r d h C p w s mode v q j k u z (O:app_obs G b e mid stop r d h C p w s mode v q j k u z):
 supplies G (at_model mid)(at_model stop) v (p 0)(p 1)(w 2)(w 10)(w 14)(w 15).
Proof.
 pose proof (application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as init.
 destruct O as [B D V F H Z].
 pose proof (ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D) as w1.
 pose proof (ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1197 ltac:(lia) B D) as w2.
 destruct B as [ce seg fund en rest rule sb gr or].
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg fund en w1 V) as budget.
 pose proof (ArithmeticProjectedSourceReserve.price 1119 1197 ltac:(lia) _ _ _ _ _ _ seg en w2 V) as pay.
 apply supply.
 - apply and_intro;[exact (ArithmeticSourceApplicationSelection.input _ _ _ fund)|apply and_intro;[exact (conditions_at _ _ _ (and_left _ _ _ en))|apply and_intro;[get budget|apply and_intro;[get budget|]]]].
   apply and_intro;eapply transitive;[exact pay|apply ArithmeticTypedModelSyntax.syntax_cover|exact pay|apply ArithmeticTypedModelSyntax.normal_cover].
 - exact init.
Qed.
End ArithmeticSourceBinderOffsets.
Print Assumptions ArithmeticSourceBinderOffsets.beta.
Print Assumptions ArithmeticSourceBinderOffsets.application.
