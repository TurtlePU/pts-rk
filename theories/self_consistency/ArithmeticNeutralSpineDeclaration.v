(** Choose one larger model for the entire original neutral spine. Every selected variable has its actual shifted declaration at its original grade there. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticNormalizedFacts ArithmeticCapturedSelectedHead ArithmeticCapturedApplicationSubstitution ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticSelectedVariableClassifier ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs.
From PTSrk.SelfConsistency Require Import ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticTypedEnvironment ArithmeticFusedZeroHead ArithmeticTypedSourceTransfer ArithmeticFusedReturnedDescent.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralSpineGrade ArithmeticSelectedStampPrefixSupply ArithmeticSelectedVariableClassifier ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticTypingShiftHeads ArithmeticTypingShiftCarrier ArithmeticTypedSourceWeakening ArithmeticTypedModelSyntax ArithmeticModelCarrier ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticOrderDeductions.
Module ArithmeticNeutralSpineDeclaration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation cls:=ArithmeticTypedEnvironmentSyntax.classified.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation orig:=ArithmeticNormalizedApplicationOrigin.parts.
Module SH:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation var:=(unary TVar).
Local Abbreviation tr:=ArithmeticOrderDeductions.transitive.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition basis G P Q n D A c r U (F:SH.parameters)(M:derives G (SH.conditions F))
 (L:derives G (inc P (src F)))(B:derives G (inc (dst F) Q))(I:derives G (inc P Q))
 (T:derives G (ty P n D A(srt c)))(N:derives G (nf P n A))(C:derives G (raw P Natural [c;r]))(S:derives G (raw P Shift [Zero;A;U])):
 derives G (priced Q r (Succ n)(xt D A) U).
Proof.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ L S) as old.
 assert (ss:derives G (fact (SH.shift_table F)(Succ(SH.shift_bound F)) Shift [Zero;A;U])).
 { eapply ArithmeticModelCarrier.original_fact;[eapply tr;[apply ArithmeticTypingShiftCarrier.source_replacement_bound|apply ArithmeticTypingShiftCarrier.replacement_shift_bound];exact M|exact (SH.source_original _ _ M)|exact (SH.shift_original _ _ M)|exact old]. }
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ L N) as sourceN.
 pose proof (ArithmeticSelectedDeclarationHead.lookup G F n D A c r U M (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ L T) sourceN (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ L C) ss) as pairs.
 apply and_intro.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ B).
   exact (ArithmeticTypingShiftHeads.normal_preserved G F n Zero A U M (ArithmeticOrderDeductions.zero _ _) sourceN ss).
 - eapply (ArithmeticTypedEnvironment.class_intro G Q r (Succ n)(xt D A) U c r);[exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I C)|apply ArithmeticOrderDeductions.reflexive|eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ B);get pairs].
Qed.
Definition base G P Q n D A r:=forall J f name T,move G J f->derives J (raw (rename_parameters f P) Natural [name;Zero])->
 derives J (ty (rename_parameters f P)(Succ(rn f n))(xt(rn f D)(rn f A))(var name) T)->
 derives J (priced (rename_parameters f Q)(rn f r)(Succ(rn f n))(xt(rn f D)(rn f A)) T).
Definition local G P F Q n D A c r (M:derives G (conditions P))(B:derives G (SH.conditions F))(I:derives G (inc P (src F)))
 (J0:derives G (inc (dst F) Q))(K:derives G (inc P Q))(T:derives G (ty P n D A(srt c)))(N:derives G (nf P n A))(C:derives G (raw P Natural [c;r])):base G P Q n D A r.
Proof.
 intros J f name U m num ty0;pose proof (m _ M) as mp;rewrite conditions_rename in mp;pose proof (m _ B) as bm;rewrite SH.conditions_rename in bm.
 pose proof (m _ T) as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t.
 pose proof (m _ N) as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in norm;pose proof (m _ C) as nv;rewrite fact_rename in nv.
 pose proof (m _ I) as i0;rewrite ArithmeticTypedSourceTransfer.includes_rename in i0;pose proof (m _ J0) as j0;rewrite ArithmeticTypedSourceTransfer.includes_rename in j0.
 pose proof (m _ K) as k0;rewrite ArithmeticTypedSourceTransfer.includes_rename in k0.
 exact (basis J (rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f c)(rn f r) U (SH.rename_parameters f F) bm i0 j0 k0 t norm nv
 (ArithmeticSelectedVariableClassifier.variable_shift J (rename_parameters f P)(rn f n)(rn f D)(rn f A) name U mp num ty0)).
Qed.
Definition window P F:=Add (Add (syntax_bound P)(normal_bound P))(Add (SH.out_bound F)(SH.out_aux_bound F)).
Theorem supply G P n D A c r X (M:derives G (conditions P))(T:derives G (ty P n D A(srt c)))(N:derives G (nf P n A))(C:derives G (raw P Natural [c;r]))
 (use:forall J f Q,move G J f->derives J (conditions Q)->derives J (inc (rename_parameters f P) Q)->base J (rename_parameters f P) Q (rn f n)(rn f D)(rn f A)(rn f r)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.shift G (Add (syntax_bound P)(normal_bound P)) X).
 intros J f F m eq sf;pose proof (m _ M) as mp;rewrite conditions_rename in mp;pose (P1:=rename_parameters f P);pose (w:=window P1 F).
 eapply (ArithmeticSourceModelWitnesses.with_model J w);intros K g R U H E mg br bu bh be modq;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i));pose (mv:=join _ _ _ _ _ m mg);pose (F1:=SH.rename_parameters g F);pose (Q:=inst (rn g w) R U H E).
 pose proof (mg _ sf) as mm;rewrite SH.conditions_rename in mm;pose proof (mv _ M) as p2;rewrite conditions_rename in p2.
 assert (s:derives K (Le (rn g w)(syntax_bound Q))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert (b:derives K (Le (rn g w)(normal_bound Q))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert (into:derives K (inc (rename_parameters fg P) Q)).
 { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ p2)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ modq)|apply and_intro]].
   - eapply tr;[|exact s];unfold w,window,P1;cbn [rename_term];change (derives K (Le (rn fg(syntax_bound P))(Add (Add (rn g(rn f(syntax_bound P)))(rn g(rn f(normal_bound P)))) (Add (rn g(SH.out_bound F))(rn g(SH.out_aux_bound F))))));rewrite !ArithmeticEquality.rename_term_comp;eapply tr;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right].
   - eapply tr;[|exact b];unfold w,window,P1;cbn [rename_term];change (derives K (Le (rn fg(normal_bound P))(Add (Add (rn g(rn f(syntax_bound P)))(rn g(rn f(normal_bound P)))) (Add (rn g(SH.out_bound F))(rn g(SH.out_aux_bound F))))));rewrite !ArithmeticEquality.rename_term_comp;eapply tr;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (out:derives K (inc (dst F1) Q)).
 { apply and_intro;[apply and_intro;[exact (SH.target_original _ _ mm)|exact (SH.target_auxiliary _ _ mm)]|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ modq)|apply and_intro]].
   - eapply tr;[|exact s];unfold w,window,F1;cbn [rename_term];eapply tr;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply tr;[|exact b];unfold w,window,F1;cbn [rename_term];eapply tr;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]. }
 eapply (use K fg Q mv modq into);eapply (local _ (rename_parameters fg P) F1 Q (rn fg n)(rn fg D)(rn fg A)(rn fg c)(rn fg r) p2 mm);[|exact out|exact into| | |].
 - pose proof (mg _ (ArithmeticSelectedStampPrefixSupply.base J F P1 mp sf eq)) as q0;rewrite ArithmeticTypedSourceTransfer.includes_rename in q0;unfold P1 in q0;rewrite ArithmeticCapturedBetaEndpoint.model_comp in q0;exact q0.
 - pose proof (mv _ T) as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t;exact t.
 - pose proof (mv _ N) as v;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in v;exact v.
 - pose proof (mv _ C) as c0;rewrite fact_rename in c0;exact c0.
Qed.
End ArithmeticNeutralSpineDeclaration.
Print Assumptions ArithmeticNeutralSpineDeclaration.supply.
