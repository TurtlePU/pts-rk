(** The actual low-grade rule observations expose the two raw contracta and
    the selected greedy table, without either endpoint being known normal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticFusedOuterSourcePass
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticSourceBetaLeafCases ArithmeticSourceApplicationObservations ArithmeticSourceModelWitnesses
 ArithmeticWorkerBodyParallelProgram ArithmeticSelectedSourceHistories ArithmeticMaximumFunctionality ArithmeticTypedSourceParallelEntries.
Module ArithmeticFusedOuterSourceTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation act:=ArithmeticParallelPassObservation.actual.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Definition at_raw q n t U y z:=And (sub q t U y)(act q n y z).
Lemma at_raw_ren q n t U y z f:rename_formula f (at_raw q n t U y z)=at_raw (ren f q)(rn f n)(rn f t)(rn f U)(rn f y)(rn f z).
Proof. unfold at_raw;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.contracted_rename,ArithmeticParallelPassObservation.actual_rename;reflexivity. Qed.
Definition certificate (q:nat->term) n t U z:=BEx (q 0) (at_raw (ren S q)(shift_term n)(shift_term t)(shift_term U)(Var 0)(shift_term z)).
Lemma certificate_ren q n t U z f:rename_formula f (certificate q n t U z)=certificate (ren f q)(rn f n)(rn f t)(rn f U)(rn f z).
Proof.
 unfold certificate,BEx,at_raw,sub,act,ArithmeticParallelPassObservation.actual,ArithmeticParallelPassViewSyntax.contracted,ArithmeticWorkerBodyParallelProgram.pass,ren;
 cbn [rename_formula rename_term];rewrite !ArithmeticCheckerFacts.fact_rename;cbn [map rename_term];repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity.
Qed.
Definition open_raw G q n t U z X (cert:derives G (certificate q n t U z))
 (use:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall y,derives J (Le y (rn f (q 0)))->
 derives J (sub (ren f q)(rn f t)(rn f U)y)->derives J (act (ren f q)(rn f n)y(rn f z))->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact cert|];apply (use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));
 [eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here]. Defined.
Definition seal G q n t U L r z (one_pass:derives G (Eq r one))(observed:derives G (next q n t U L r z)):
 derives G (certificate q n t U z).
Proof.
 eapply ex_elim;[exact observed|];unfold shift_formula;rewrite certificate_ren.
 match goal with |-derives (?F::?J) _=>pose (h:=here J F) end.
 pose proof (and_right _ _ _ h) as val.
 pose proof (ArithmeticFusedOuterSourcePass.pass _ (ren S q) (shift_term n)(Var 0)(shift_term z)(shift_term r)
  (under _ _ _ (renaming _ _ S one_pass)) (and_right _ _ _ (and_right _ _ _ val))) as edge.

 unfold certificate,BEx;eapply ex_intro with (t:=Var 0);unfold inst,at_raw,sub,act,ArithmeticParallelPassViewSyntax.contracted,
 ArithmeticParallelPassObservation.actual,ArithmeticWorkerBodyParallelProgram.pass;cbn [subst_formula subst_term replace_zero].
 rewrite !ArithmeticCheckerFacts.fact_subst;unfold ren;cbn [map subst_term replace_zero];fold shift_term;rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact (and_left _ _ _ h)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ val))|exact edge]].
Defined.
Definition joint q n t C U u z:=And (frm q) (And (certificate q n t U u) (certificate q n C U z)).
Lemma joint_ren q n t C U u z f:rename_formula f (joint q n t C U u z)=joint (ren f q)(rn f n)(rn f t)(rn f C)(rn f U)(rn f u)(rn f z).
Proof. unfold joint;cbn [rename_formula];rewrite ArithmeticParallelPassObservation.frame_rename,!certificate_ren;reflexivity. Qed.
Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (o:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (one_pass:derives G (Eq (p 12) one)):derives G (joint (shared v q)(p 2)(wt 7)(wc 7)(wx 7) u z).
Proof.
 destruct o as [base guard digit frame subject classifier].
 apply and_intro;[exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ frame)|apply and_intro];eapply seal;
 first [exact one_pass|exact (and_right _ _ _ subject)|exact (and_right _ _ _ classifier)].
Defined.
Definition application G b e mid stop r d h C p w s mode v q j k u z
 (o:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (one_pass:derives G (Eq (w 15) one)):derives G (joint (shared v q)(p 0)(ArithmeticTypedSourceParallelEntries.subject mode w)(w 11)(w 2) u z).
Proof.
 destruct o as [base child digit frame subject classifier].
 apply and_intro;[exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ frame)|apply and_intro];eapply seal;
 first [exact one_pass|exact (and_right _ _ _ subject)|exact (and_right _ _ _ classifier)].
Defined.
End ArithmeticFusedOuterSourceTrace.
Print Assumptions ArithmeticFusedOuterSourceTrace.application.
Print Assumptions ArithmeticFusedOuterSourceTrace.beta.
