(** Substitution into an existing lambda preserves its two interface grades.
    The returned body's stamp may change throughout its tree. The actual
    two independent copy graphs identify that stamp with its graded copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionFrame
 ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionRequest ArithmeticStampCopyStorage ArithmeticStampCopyCases ArithmeticStampCopyProgram ArithmeticStampCopyViews
 ArithmeticStampCopyResult ArithmeticRetainedLambdaChild ArithmeticStampCopyInspection ArithmeticCopiedGradeRecovery ArithmeticUniformStampObservers
 ArithmeticUniformLambdaView ArithmeticUniformRankedNodes ArithmeticStampCopyAgreementRows ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRetainedLambdaGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=binder_stamp.
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation tables:=ArithmeticStampCopyStorage.tables.
Local Abbreviation dst:=ArithmeticRankedSubstitutionFrame.dst.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation copied:=ArithmeticStampCopyProgram.copied.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation frame:=ArithmeticRankedSubstitutionRequest.node.
Local Abbreviation base:=ArithmeticRankedSubstitutionFrame.setup.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition at_node G p q s k j m x B u V C W R label a v al bl ag bg dom ah bh
 (M:derives G (model_at p))(T:tables G p)(S:rq G p (Binder true) s k j m x (lam B u))
 (Q:derives G (models q))(CM:derives G (cm V R (Succ W) C))(RM:derives G (raw W R (Succ W)))
 (A:derives G (copied C V (p 11) k (source (Binder true) s)(stamp (Binder true) s) label))
 (H:derives G (view q a m B u label v al bl ag bg dom ah bh)):derives G (And (Eq (s 10) dom)(Eq (s 7) bg)).
Proof.
 pose (r:=base (frame S));pose proof (ArithmeticRetainedLambdaChild.body G p s k j m x B u M T S) as child.
 pose proof (ArithmeticRankedSubstitutionFrame.premises (frame S)) as old;destruct old as [oldL oldR].
 pose proof (ArithmeticRankedSubstitutionFrame.target_model r) as target;pose proof (ArithmeticRankedSubstitutionFrame.operation_model r) as raw0.
 pose proof (ArithmeticStampCopyStorage.graph T) as first.
 eapply (ArithmeticStampCopyViews.binder G V C W R (p 11) k (s 2)(s 3)(s 4)(s 5)(s 11)(s 10) true label);[exact CM|exact A|].
 intros J f l h mv eq left right;pose proof (mv _ H) as hh;rewrite ArithmeticUniformLambdaView.parts_ren in hh.
 pose proof (transitivity _ _ _ _ (symmetry _ _ _ eq) (and_left _ _ _ hh)) as pair.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ pair)) as dn.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ pair)) as body.
 pose (p0:=ren f p);pose (q0:=ren f q);pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 assert (Z:derives J (entry (pars q0)(rn f a)(Succ(rn f m))(rn f u) h (rn f bg)(rn f bh))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_left;do 2 eapply and_right;exact hh];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact body]. }
 cbn [rename_formula];apply and_intro;[exact dn|].
 eapply (ArithmeticCopiedGradeRecovery.recover J p0 (pars q0)(rn f V)(rn f C)(rn f W)(rn f R) (rn f(s 0))(Succ(rn f(s 1)))(rn f(s 3))(rn f(s 5))(rn f(s 7))(rn f(s 9))(Succ(rn f k))(Succ(rn f m))(rn f u) h (rn f a)(Succ(rn f m))(rn f bg)(rn f bh)).
 - exact (ArithmeticRankedOccurrenceInduction.lift_model G p J f mv M).
 - pose proof (mv _ oldR) as h0;unfold ArithmeticRankedRedexCases.right,entry in h0;rewrite fact_rename in h0;exact h0.
 - apply and_intro;[pose proof (mv _ first) as h0;unfold ArithmeticStampCopyCases.model_at in h0;rewrite ArithmeticStampCopyProgram.model_rename in h0;exact h0|apply and_intro;[pose proof (mv _ CM) as h0;rewrite ArithmeticStampCopyProgram.model_rename in h0;exact h0|apply and_intro]].
   + pose proof (mv _ raw0) as h0;rewrite ArithmeticCheckerFacts.model_rename in h0;exact h0.
   + pose proof (mv _ RM) as h0;rewrite ArithmeticCheckerFacts.model_rename in h0;exact h0.
 - pose proof (mv _ target) as h0;unfold model_at in h0;rewrite model_rename in h0;exact h0.
 - get qq.
 - pose proof (mv _ child) as h0;rewrite ArithmeticStampCopyResult.output_rename in h0;exact h0.
 - exact right.
 - exact Z.
Qed.
End ArithmeticRetainedLambdaGrades.
Print Assumptions ArithmeticRetainedLambdaGrades.at_node.
