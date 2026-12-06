(** Eliminate the literal finite-model existences at the selected carriers.
    Each continuation can use arbitrary existing arithmetic deductions in
    the scope of the fresh table witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticEquality ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence
 ArithmeticTypingOffsetModelTelescope ArithmeticPositiveModelTelescope ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypedModels
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOffsetObserver.
Module ArithmeticFusedZeroModelChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Definition typed G W A (step:forall K f,move G K f->forall R N T I,
 derives K (ArithmeticTypedModelSyntax.point (rename_term f W) R N T I)->
 (forall t,In t [R;N;T;I]->derives K (Le t (rename_term f (ArithmeticTypedModelSyntax.storage W))))->derives K (rename_formula f A)):derives G A.
Proof.
 eapply (eliminate 4 (ArithmeticTypedModelSyntax.storage W));[|exact (ArithmeticTypedModels.construct G W)].
 eapply (step _ (fun i=>4+i) (raised 4 (ArithmeticTypedModelSyntax.storage W) G _) (Var 3) (Var 2) (Var 1) (Var 0));[apply here|].
 intros t H.
 assert (B:match t with Var i=>i<4|_=>False end).
 { cbn [In] in H;destruct H as [<-|[<-|[<-|[<-|H]]]];try contradiction;cbn;lia. }
 destruct t as [i| | | | | ];try contradiction.
 apply under;exact (ArithmeticClauseAssignments.variable_bound 4 (ArithmeticTypedModelSyntax.storage W) G i B).
Defined.
Definition observer G P A (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (L:derives G (Le ArithmeticFusedOffsetObserver.floor (ArithmeticTypingOffsetParameters.src_bound P)))
 (step:forall K f,move G K f->forall U I,derives K (conditions (ArithmeticFusedOffsetObserver.observer
 (ArithmeticTypingOffsetParameters.rename_parameters f P) U I))->derives K (rename_formula f A)):derives G A.
Proof. eapply (eliminate 2 ArithmeticFusedOffsetObserver.cap);[|exact (ArithmeticFusedOffsetObserver.construct G P MP L)].
 exact (step _ (fun i=>2+i) (raised 2 _ G _) (Var 1) (Var 0) (here _ _)). Defined.
Definition offset_at G C R N h W D A
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C))) (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (step:forall K f,move G K f->forall q:nat->term,derives K (ArithmeticTypingOffsetSetup.conditions
 (ArithmeticSupportedLiftNumerics.selected (rename_term f C) (rename_term f R) (rename_term f N) (rename_term f h)
 (rename_term f W) (rename_term f D) q))->derives K (rename_formula f A)):derives G A.
Proof.
 pose (p:=ArithmeticTypingOffsetModelTelescope.requests C R N h W (ArithmeticSupportedLiftNumerics.floor D h)).
 apply (ArithmeticTypingOffsetModelTelescope.with_models G C R N h W (ArithmeticSupportedLiftNumerics.floor D h) A MR MN).
 match goal with |-derives ?K _=>assert (mv:move G K (fun j=>24+j)) by
 (intros X HX;apply under;exact (ArithmeticPositiveModelTelescope.push p G X HX)) end.
 apply (step _ _ mv (fun i=>Var (23-i))).
 unfold ArithmeticTypingOffsetModelTelescope.frame_instance,ArithmeticSupportedLiftNumerics.selected.
 match goal with |-derives (?X::_) ?Y=>replace X with Y;[apply here|] end.
 unfold ArithmeticTypingOffsetModelTelescope.frame_instance,ArithmeticSupportedLiftNumerics.selected,up;rewrite ArithmeticSupportedLiftActions.floor_rename;reflexivity.
Defined.
Definition offset_aux G C R h W D A
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (step:forall K f,move G K f->forall N (q:nat->term),derives K (ArithmeticTypingOffsetSetup.conditions
 (ArithmeticSupportedLiftNumerics.selected (rename_term f C) (rename_term f R) N (rename_term f h) (rename_term f W) (rename_term f D) q))->
 derives K (rename_formula f A)):derives G A.
Proof.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G C R (Succ C) (Succ C))|].
 match goal with |-derives ?K _=>assert (m:move G K Datatypes.S) by (intros X HX;apply under,renaming;exact HX) end.
 pose proof (m _ MR) as MM;rewrite ArithmeticCheckerFacts.model_rename in MM.
 eapply (offset_at _ (shift_term C) (shift_term R) (Var 0) (shift_term h) (shift_term W) (shift_term D));[exact MM|eapply and_right;apply here|].
 intros K f mv q H;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (step K (fun i=>f (Datatypes.S i))).
 - intros X HX;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (mv _ (m _ HX)).
 - unfold shift_term in H;rewrite !ArithmeticEquality.rename_term_comp in H;exact H.
Defined.
Definition offset G C h W D A
 (step:forall K f,move G K f->forall R N (q:nat->term),derives K (ArithmeticTypingOffsetSetup.conditions
 (ArithmeticSupportedLiftNumerics.selected (rename_term f C) R N (rename_term f h) (rename_term f W) (rename_term f D) q))->
 derives K (rename_formula f A)):derives G A.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G C (Succ C))|].
 match goal with |-derives ?K _=>assert (m:move G K Datatypes.S) by (intros X HX;apply under,renaming;exact HX) end.
 eapply (offset_aux _ (shift_term C) (Var 0) (shift_term h) (shift_term W) (shift_term D));[eapply and_right;apply here|].
 intros K f mv N q H;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (step K (fun i=>f (Datatypes.S i))).
 - intros X HX;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (mv _ (m _ HX)).
 - unfold shift_term in H;rewrite !ArithmeticEquality.rename_term_comp in H;exact H.
Defined.
End ArithmeticFusedZeroModelChoice.
Print Assumptions ArithmeticFusedZeroModelChoice.typed.
Print Assumptions ArithmeticFusedZeroModelChoice.offset.
Print Assumptions ArithmeticFusedZeroModelChoice.observer.
