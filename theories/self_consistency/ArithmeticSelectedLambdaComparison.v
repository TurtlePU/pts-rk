(** Read both component grades of a directly exposed lambda on the actual
    returned rank row. At a selected variable the stamp is copied verbatim
    and the body of the replacement is lifted at the successor cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticScopeViews ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView
 ArithmeticOffsetGradeRecovery ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticLambdaGradeDecoration ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticUniformLambdaView ArithmeticStampCopyProgram ArithmeticStampCopyViews ArithmeticWorkerBodyLabelledLambda ArithmeticSourceModelWitnesses.
Module ArithmeticSelectedLambdaComparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact.
Local Abbreviation om:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation scoped R W n u:=(ArithmeticCheckerFacts.fact R (Succ W) Scope [n;u]).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation label:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition body_offset G O Y S0 k delta A t B u (M:derives G (om O Y (Succ O) S0 (Succ O)))
 (H:derives G (off S0 (Succ O) k delta (lam A t)(lam B u))):derives G (off S0 (Succ O)(Succ k) delta t u).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticOffsetShiftNodeView.node_view G LamNode O Y (Succ O) S0 k delta A t (lam B u) M H)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticOffsetShiftProgram.fact_rename.
 match goal with |-derives (?F::?D) _=>pose proof (here D F) as row end.
 pose proof (and_left _ _ _ row) as e;unfold ArithmeticClauseFormula.up in e;rewrite binary_rename in e.
 eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact row];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;eapply binary_second;exact e].
Qed.
Definition source X:=ArithmeticOffsetGradeRecovery.table (ArithmeticRankStampWitness.carrier (obs X))(ranks X)(syntax_table (obs X))(Succ(syntax_bound (obs X))).
Theorem same_stamp G X p n D A t cv i j l h r z d m B u s v l0 r0 a0 b0 c0 h0 j0 O Y S0 k delta
 (M:derives G (ready X))(P:derives G (models p))(L:derives G (label X n D A t cv i j l h r z))
 (H:derives G (view p d m B u s v l0 r0 a0 b0 c0 h0 j0))(E:derives G (Eq s (bind cv i l r)))
 (OM:derives G (om O Y (Succ O) S0 (Succ O)))(SH:derives G (off S0 (Succ O) k delta (lam A t)(lam B u)))
 (SC:derives G (scoped (p 3)(p 1) m (lam B u))):derives G (And (Eq i c0)(Eq j b0)).
Proof.
 pose proof (transitivity _ _ _ _ (symmetry _ _ _ E) (and_left _ _ _ H)) as pair.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ pair)) as dom.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ pair)) as body.
 pose proof (body_offset _ _ _ _ _ _ _ _ _ _ OM SH) as lift.
 assert (orig:derives G (ArithmeticRankedRedexCases.entry (source X) Zero (Succ n) t r j z)).
 { eapply and_left;eapply and_right;eapply and_left;do 2 eapply and_right;exact L. }
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as targ.
 assert (new:derives G (ArithmeticRankedRedexCases.entry (pars p) d (Succ m) u r b0 j0)).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;exact targ];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact body]. }
 apply and_intro;[exact dom|].
 eapply (ArithmeticOffsetGradeRecovery.offset_grade G (source X)(pars p)(p 1)(p 3) O S0 Y Zero (Succ n) t r j z (Succ k) delta (Succ m) u d b0 j0);
 [unfold source,ArithmeticRankedRedexCases.model_at;get M|exact orig|get P|exact new|get P|exact OM|exact lift|].
 eapply and_right;eapply (ArithmeticScopeViews.node_children G LamNode);[get P|exact SC].
Qed.
Theorem selected G X p n D A t cv i j l h r z d m B u s v l0 r0 a0 b0 c0 h0 j0 O Y S0 k delta V C W R cut x old
 (M:derives G (ready X))(P:derives G (models p))(L:derives G (label X n D A t cv i j l h r z))
 (H:derives G (view p d m B u s v l0 r0 a0 b0 c0 h0 j0))
 (OM:derives G (om O Y (Succ O) S0 (Succ O)))(SH:derives G (off S0 (Succ O) k delta (lam A t)(lam B u)))
 (SC:derives G (scoped (p 3)(p 1) m (lam B u)))
 (RM:derives G (raw W R (Succ W)))(CM:derives G (ArithmeticStampCopyProgram.model V R (Succ W) C))
 (CP:derives G (ArithmeticStampCopyProgram.copied C V (bind cv i l r) cut (unary TVar x) old s))
 (N:derives G (number (obs X) x cut)):derives G (And (Eq i c0)(Eq j b0)).
Proof.
 eapply same_stamp;[exact M|exact P|exact L|exact H| |exact OM|exact SH|exact SC].
 apply symmetry;eapply (ArithmeticStampCopyViews.selected_variable G V C W R (syntax_bound (obs X))(syntax_table (obs X)));[exact RM|eapply original_model;get M|exact CM|exact CP|exact N].
Qed.
End ArithmeticSelectedLambdaComparison.
Print Assumptions ArithmeticSelectedLambdaComparison.selected.
