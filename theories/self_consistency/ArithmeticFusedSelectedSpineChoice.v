(** A certified proper child can replace its original independently
    chosen stamp. Its typing determines the exact requested grade,
    whether the parent is selecting its operator or its operand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankStampWitness ArithmeticRankStampNodes
 ArithmeticRankStampRequest ArithmeticOriginalApplicationBody ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineRows ArithmeticFusedSelectedSpineTable
 ArithmeticFusedSelectedSpineView ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineChoice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation request:=ArithmeticRankStampRequest.request. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation branch:=ArithmeticFusedSelectedSpineView.branch.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition available X Z t T:=exists_block 1 (width X)(row (lift 1 X)(up 1 Z)(up 1 t)(up 1 T)(Var 0)).
Definition choice X Z t T:=Or (Not(app_head t))(available X Z t T).
Lemma available_ren X Z t T f:rename_formula f (available X Z t T)=available (ren f X)(rn f Z)(rn f t)(rn f T).
Proof. unfold available;rewrite block_rename,row_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma available_sub X Z t T f:subst_formula f (available X Z t T)=available (sub f X)(st f Z)(st f t)(st f T).
Proof. unfold available;rewrite block_subst,row_sub,sub_lift,!lifted_up;reflexivity. Qed.
Lemma choice_ren X Z t T f:rename_formula f (choice X Z t T)=choice (ren f X)(rn f Z)(rn f t)(rn f T).
Proof. unfold choice,Not;cbn [rename_formula];rewrite app_ren,available_ren;reflexivity. Qed.
Lemma choice_sub X Z t T f:subst_formula f (choice X Z t T)=choice (sub f X)(st f Z)(st f t)(st f T).
Proof. unfold choice,Not;cbn [subst_formula];rewrite app_sub,available_sub;reflexivity. Qed.
Definition store G X Z t T l (L:derives G (Le l(width X)))(E:derives G (row X Z t T l)):derives G (available X Z t T).
Proof. eapply (ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>l));[intros;exact L|rewrite row_sub,assign_lift,!assign_up;exact E]. Defined.
Definition open_choice G X Z t T result (H:derives G (available X Z t T))
 (go:forall J f l,mv G J f->derives J (row (ren f X)(rn f Z)(rn f t)(rn f T)l)->derives J (rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition label_equal G X n D t grade l l' h (E:derives G (Eq l l'))(H:derives G (payload X n D t grade l h)):derives G (payload X n D t grade l' h).
Proof.
 pose proof (eq_subst G l l' (payload (ren S X)(shift_term n)(shift_term D)(shift_term t)(shift_term grade)(Var 0)(shift_term h)) E) as v.
 unfold inst in v;rewrite !payload_sub,!sub_shift,!instantiate_shift_term in v;exact (v H).
Defined.
Theorem value G X n D Z t T l grade A B a i b j
 (M:derives G (ready X))(S:derives G(model X n D Z))(R:derives G(row X Z t T l))(Q:derives G(request (obs X)n D T grade A B a i b j)):
 derives G(payload X n D t grade l Zero).
Proof.
 eapply ArithmeticFusedSelectedSpineView.read;[exact S|exact R|];intros K f u v o m et original el _ _;rewrite payload_ren.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ Q) as ask;rewrite ArithmeticRankStampRequest.request_rename in ask.
 pose (Y:=obs(ren f X));pose (sort:=and_left _ _ _ (and_right _ _ _ original)).
 assert (aligned:derives K (Eq (rn f grade)(o 5))).
 { eapply (ArithmeticRankStampRequest.at_sorted K Y (rn f n)(rn f D)(rn f T)(rn f grade)(rn f A)(rn f B)(rn f a)(rn f i)(rn f b)(rn f j)(o 4));
   [field mm|field sort|apply and_intro;field sort|exact ask]. }
 eapply label_equal;[apply symmetry;exact el|].
 eapply (ArithmeticOriginalApplicationBody.payload_equal K (ren f X)(rn f n)(rn f D)(app u v)(rn f t)(o 5)(rn f grade));
 [apply symmetry;exact et|apply symmetry;exact aligned|].
 field (and_right _ _ _ (and_right _ _ _ original)).
Qed.
Theorem update G X n D Z t T grade old flag A B a i b j result
 (M:derives G (ready X))(S:derives G(model X n D Z))(P:derives G (payload X n D t grade old flag))
 (Q:derives G(request (obs X)n D T grade A B a i b j))(H:derives G (choice X Z t T))
 (go:forall K f l h,mv G K f->derives K(payload (ren f X)(rn f n)(rn f D)(rn f t)(rn f grade)l h)->
   derives K(branch (ren f X)(rn f Z)(rn f t)(rn f T)l)->derives K(rename_formula f result)):derives G result.
Proof.
 eapply or_elim;[exact H| |].
 - rewrite <- (ArithmeticInductionSyntax.rename_identity result);eapply (go _ (fun t=>t) old flag);[intros U v;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact v| |].
   + pose proof P as p0;rewrite <-(ArithmeticInductionSyntax.rename_identity (payload X n D t grade old flag)),payload_ren,!ArithmeticClauseRenaming.term_identity in p0;rewrite !ArithmeticClauseRenaming.term_identity;apply under;exact p0.
   + apply or_left;rewrite ArithmeticClauseRenaming.term_identity;apply here.
 - eapply open_choice;[apply here|];intros K f l m e;pose (both:=fun (U:formula)(v:derives G U)=>m U (under _ _ _ v)).
   pose proof (both _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
   pose proof (both _ S) as ss;rewrite ArithmeticFusedSelectedSpineTable.model_ren in ss.
   pose proof (both _ Q) as qq;rewrite ArithmeticRankStampRequest.request_rename in qq.
   eapply (go K f l Zero both);[eapply value;[exact mm|exact ss|exact e|exact qq]|apply or_right;exact e].
Qed.
End ArithmeticFusedSelectedSpineChoice.
Print Assumptions ArithmeticFusedSelectedSpineChoice.update.
