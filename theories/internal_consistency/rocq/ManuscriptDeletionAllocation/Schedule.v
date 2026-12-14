(** Register order follows the deletion walk. The lookup stages occupy
    consecutive 256-level intervals before the final raw receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptSignedSubstitution Require Window.
From ManuscriptDeletionWalk Require Invariant Services ApplicationWindow ProductFunding.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionAllocation Require Tables.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition params v V H W R L K P (a:env) T i:=nth i
 [V;H;R;W;it 256 v;a 0;it 512 v;a 1;it 768 v;a 2;it 1024 v;a 3;
  Room.raw v;P;Room.six v;a 4;Room.marks v;a 5;L;K;it 1088 v;it 1088 v;
  Room.raw v;Room.six v;T;Room.raw v;Window.compact v;a 6;Window.calls v;a 7;v]Zero.
Lemma target G t:le G(ArithmeticRawSubstitutionModelSyntax.target t)(it 256 t).
Proof. pose proof(Window.expression G(ArithmeticRawSubstitutionModelSyntax.target(Var 0))
 (fun _=>t)t 256(fun _=>reflexive _ _)ltac:(vm_compute;lia))as b.
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in b;exact b. Qed.
Lemma shift G t:le G(ArithmeticShiftEnvelopes.limit t)(it 256 t).
Proof. pose proof(Window.expression G(ArithmeticShiftEnvelopes.limit(Var 0))
 (fun _=>t)t 256(fun _=>reflexive _ _)ltac:(vm_compute;lia))as b.
 rewrite ArithmeticShiftEnvelopes.limit_subst in b;exact b. Qed.
Lemma square G t:le G(ArithmeticSubstitutionTransportCarrier.limit t)(it 256 t).
Proof. pose proof(Window.expression G(ArithmeticSubstitutionTransportCarrier.limit(Var 0))
 (fun _=>t)t 256(fun _=>reflexive _ _)ltac:(vm_compute;lia))as b.
 rewrite ArithmeticSubstitutionTransportCarrier.limit_subst in b;exact b. Qed.
Lemma services G v V H W R L K P a T
 (w:le G W v)(s:le G V v)(src:derives G(RawViews.old W R))
 (lab:derives G(CertificateLabels.model L K))(raw:derives G(RawViews.old(Room.raw v)P))
 (rows:Tables.chosen G v P a)(trace:derives G(Rewrite.table(Room.six v)T)):
 derives G(Services.fixed(params v V H W R L K P a T)).
Proof.
 pose proof(fun i h=>snd(rows i h))as row.
 unfold Services.fixed. apply and_intro.
 - apply and_intro;[exact src|].
   apply and_intro;[exact (row 0 ltac:(lia))|].
   apply and_intro;[exact (row 1 ltac:(lia))|].
   apply and_intro;[exact (row 2 ltac:(lia))|].
   apply and_intro;[exact (row 3 ltac:(lia))|].
   apply and_intro;[exact raw|].
   apply eq_reflexivity.
 - apply and_intro.
   + unfold Services.limits;cbn [Services.together];repeat apply and_intro.
     * exact(Window.scope_budget G v W w).
     * exact(target G(it 256 v)).
     * exact(ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G v).
     * exact(Window.scope_budget G(it 512 v)(it 512 v)(reflexive _ _)).
     * exact(shift G(it 768 v)).
     * exact(square G(it 1024 v)).
     * apply reflexive.
     * apply eq_reflexivity.
   + unfold Services.receivers;cbn [Services.together].
     apply and_intro;[exact(row 4 ltac:(lia))|].
     apply and_intro;[exact(row 5 ltac:(lia))|].
     apply and_intro;[exact lab|].
     apply and_intro;[exact trace|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[exact(ArithmeticTermTowerBounds.height_monotone 1536 1792 ltac:(lia) G v)|].
     apply and_intro;[exact(ArithmeticTermTowerBounds.height_monotone 1344 1536 ltac:(lia) G v)|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[exact(ArithmeticTermTowerBounds.height_monotone 1120 1280 ltac:(lia) G v)|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[exact(transitive _ _ _ _ s(ArithmeticTermTowerBounds.increasing 1536 G v))|].
     apply and_intro;[exact(ArithmeticTermTowerBounds.height_monotone 1120 1280 ltac:(lia) G v)|].
     apply and_intro;[apply reflexive|].
     apply eq_reflexivity.
Qed.
Lemma fees G v V H W R L K P a T(w:le G W v)(s:le G V v):
 derives G(Bank.fees(params v V H W R L K P a T)v).
Proof. unfold Bank.fees;repeat apply and_intro;first[exact s|exact w|apply reflexive|
 exact(ArithmeticTermTowerBounds.height_monotone 1344 1536 ltac:(lia) G v)|
 exact(ArithmeticTermTowerBounds.height_monotone 1376 1536 ltac:(lia) G v)]. Qed.
Lemma widths G v V H W R L K P a T(s:le G V v):
 derives G(Six.widths(params v V H W R L K P a T)).
Proof. unfold Six.widths,ProductFunding.funds,ApplicationWindow.banks;
 repeat apply and_intro;first[exact s|apply eq_reflexivity|apply reflexive]. Qed.
Print Assumptions services.
Print Assumptions fees.
Print Assumptions widths.
