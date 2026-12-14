(** Allocate the single-insertion and arbitrary-prefix observers once for
    the whole original typing. Every declaration uses the same two setups. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticNormalizedFacts
 ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedSourceWeakening
 ArithmeticTypingShiftSetup ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelSyntax ArithmeticTypingShiftModelLimits ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetModelTelescope ArithmeticPositiveModelTelescope ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticRankStampWitness ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport.
Module ArithmeticSelectedStampPrefixSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module SH:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Module OF:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation source:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Definition compose G K J f g (a:ext G K f) (b:ext K J g):ext G J (fun i=>g(f i)).
Proof. intros X H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (b _ (a _ H)). Defined.
Definition shift_tail G B R N A (T:derives G (ArithmeticTypingShiftModelSyntax.package B R N))
 (go:forall J f S1,ext G J f->SH.src_bound S1=rn f B->derives J (SH.conditions S1)->derives J (rename_formula f A)):derives G A.
Proof. eapply eliminate;[|exact T];unfold raise;eapply (go _ (fun i=>9+i)
 (ArithmeticTypingShiftModelLimits.instance (up 9 B) (up 9 R) (up 9 N) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)));
 [apply ArithmeticSourceModelWitnesses.under_block|reflexivity|apply here]. Defined.
Definition shift G B A (go:forall J f S1,ext G J f->SH.src_bound S1=rn f B->derives J (SH.conditions S1)->derives J (rename_formula f A)):derives G A.
Proof. eapply eliminate;[|exact (ArithmeticTypingShiftAllModels.construct G B)];unfold raise.
 match goal with |-derives (?F::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (ArithmeticTypingShiftAllModels.storage B) F) end.
 eapply (shift_tail _ (up 2 B) (Var 1) (Var 0));[apply here|].
 intros J f S1 v E M;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply go;[exact (compose _ _ _ _ _ m v)|unfold up in E;rewrite rename_term_comp in E;exact E|exact M]. Defined.
Definition offset_tail G C R N d A (MR:derives G (model C R (Succ C))) (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (go:forall J f F,ext G J f->OF.src_bound F=rn f C->OF.amount F=rn f d->derives J (ArithmeticTypingOffsetSetup.conditions F)->derives J (rename_formula f A)):derives G A.
Proof. eapply (ArithmeticTypingOffsetModelTelescope.with_models G C R N d Zero Zero);[exact MR|exact MN|].
 unfold raise;eapply (go _ (fun i=>24+i) (ArithmeticTypingOffsetModelTelescope.frame_instance C R N d Zero Zero));
 [|reflexivity|reflexivity|apply here]. intros X H;apply under;exact (ArithmeticPositiveModelTelescope.push (ArithmeticTypingOffsetModelTelescope.requests C R N d Zero Zero) G _ H). Defined.
Definition offset G C d A
 (go:forall J f F,ext G J f->OF.src_bound F=rn f C->OF.amount F=rn f d->derives J (ArithmeticTypingOffsetSetup.conditions F)->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G C (Succ C))|].
 match goal with |-derives (?B::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G B);pose proof (and_right _ _ _ (here K B)) as mm end.
 eapply ex_elim;[eapply (ArithmeticNormalizedModelExistence.exists_model _ (shift_term C) (Var 0) (Succ (shift_term C)) (Succ (shift_term C)))|].
 match type of mm with derives ?J _=>match goal with |-derives (?B::?K) _=>pose (v:=ArithmeticSourceModelWitnesses.under_binder J B);pose proof (and_right _ _ _ (here K B)) as nn end end.
 unfold shift_formula;eapply (offset_tail _ (shift_term (shift_term C)) (Var 1) (Var 0) (shift_term (shift_term d)));
 [pose proof (v _ mm) as mr;rewrite model_rename in mr;exact mr|exact nn|].
 intros J f U w E D M;rewrite !ArithmeticDomainSyntax.rename_formula_comp;eapply go;[exact (compose _ _ _ _ _ (compose _ _ _ _ _ m v) w)|
 unfold shift_term in E;rewrite !rename_term_comp in E;exact E|unfold shift_term in D;rewrite !rename_term_comp in D;exact D|exact M]. Defined.
Definition base G S1 P (MP:derives G (conditions P)) (MS:derives G (SH.conditions S1))
 (BS:SH.src_bound S1=Add (syntax_bound P) (normal_bound P)):derives G (ArithmeticTypedSourceTransfer.includes P (src S1)).
Proof. apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact MP|apply and_intro;[apply and_intro;[exact (SH.source_original _ _ MS)|exact (SH.source_auxiliary _ _ MS)]|]].
 change (derives G (And (Le (syntax_bound P) (SH.src_bound S1)) (Le (normal_bound P) (SH.src_bound S1))));rewrite BS.
 apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition headroom S1 P:=Add (Add (syntax_bound P) (normal_bound P)) (Add (Add (SH.out_bound S1) (SH.out_aux_bound S1)) (ArithmeticRankStampWitness.carrier P)).
Definition ready G S1 F P (MP:derives G (conditions P)) (MS:derives G (SH.conditions S1))
 (MF:derives G (ArithmeticTypingOffsetSetup.conditions F)) (BASE:derives G (ArithmeticTypedSourceTransfer.includes P (src S1)))
 (B:OF.src_bound F=headroom S1 P) (D:OF.amount F=normal_bound P):
 derives G (And (ArithmeticSelectedDeclarationHead.inputs S1 F P) (ArithmeticSelectedDeclarationTransport.frame F P)).
Proof.
 assert (targets:derives G (ArithmeticTypedSourceTransfer.models (source F))) by
 (apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ MF)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ MF)]).
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes (dst S1) (source F))).
 { apply and_intro;[apply and_intro;[exact (SH.target_original _ _ MS)|exact (SH.target_auxiliary _ _ MS)]|apply and_intro;[exact targets|]].
   change (derives G (And (Le (SH.out_bound S1) (OF.src_bound F)) (Le (SH.out_aux_bound S1) (OF.src_bound F))));rewrite B;unfold headroom.
   apply and_intro.
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDigitBounds.extend_left|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. }
 apply and_intro;[apply and_intro;[exact MS|apply and_intro;[exact BASE|apply and_intro;assumption]]|apply and_intro;[exact MF|apply and_intro]].
 - apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact MP|apply and_intro;[exact targets|]].
   change (derives G (And (Le (syntax_bound P) (OF.src_bound F)) (Le (normal_bound P) (OF.src_bound F))));rewrite B;unfold headroom.
   apply and_intro;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right|
   apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
 - rewrite D;apply reflexive.
Defined.
Definition space F P:=Le (ArithmeticRankStampWitness.carrier P) (ArithmeticOffsetSubstitutionSetup.source_bound (OF.substitutions F)).
Lemma space_ren F P f:rename_formula f (space F P)=space (OF.rename_parameters f F) (rename_parameters f P).
Proof. reflexivity. Qed.
Theorem supply G P A (M:derives G (conditions P))
 (go:forall J f S1 F,ext G J f->derives J (ArithmeticSelectedDeclarationHead.inputs S1 F (rename_parameters f P))->
 derives J (ArithmeticSelectedDeclarationTransport.frame F (rename_parameters f P))->derives J (space F (rename_parameters f P))->derives J (rename_formula f A)):derives G A.
Proof.
 eapply (shift G (Add (syntax_bound P) (normal_bound P)));intros J f S1 m b ms;pose (Y:=rename_parameters f P).
 pose proof (m _ M) as yy;rewrite conditions_rename in yy;pose proof (base J S1 Y yy ms b) as inc.
 eapply (offset J (headroom S1 Y) (normal_bound Y));intros K q F v c d mm;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (v _ yy) as Y0;rewrite conditions_rename in Y0;pose proof (v _ ms) as S0;rewrite SH.conditions_rename in S0.
 pose proof (v _ inc) as I;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticTypedSourceWeakening.source_rename in I.
 pose proof (ready K (SH.rename_parameters q S1) F (rename_parameters q Y) Y0 S0 mm I c d) as r.
 assert (e:rename_parameters q Y=rename_parameters (fun i=>q(f i)) P).
 { unfold Y,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply rename_term_comp. }
 assert (sp:derives K (space F (rename_parameters q Y))).
 { unfold space;eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_input_bound _ F mm)].
   rewrite c;change (derives K (Le (ArithmeticRankStampWitness.carrier (rename_parameters q Y)) (headroom (SH.rename_parameters q S1) (rename_parameters q Y)))).
   eapply transitive;apply ArithmeticDigitBounds.extend_left. }
 rewrite e in r,sp;eapply go;[exact (compose _ _ _ _ _ m v)|eapply and_left;exact r|eapply and_right;exact r|exact sp].
Qed.
End ArithmeticSelectedStampPrefixSupply.
Print Assumptions ArithmeticSelectedStampPrefixSupply.supply.
