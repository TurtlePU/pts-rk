(** Give the deletion walk its ten real tables on the original tower. The
    incoming packet fixes the old certificate, subject, marks and classifier. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticSourceModelWitnesses
 ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticWorkerBodyCut ArithmeticAdditionCancellation ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptCompactEntry Require Packet.
From ManuscriptDeletionWalk Require Services Invariant.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionAllocation Require Tables Schedule Endpoint.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptCompactBinder Require Branch.
From ManuscriptCompactHit Require Children Reserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G a b := (derives G (Le a b)).
Local Abbreviation rn := rename_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation act f := (mapped (rn f)).

Record bank G (p:env) next : Type := {
  old_six : derives G (TypingProgram.model (p 0) (p 2) (Succ (p 3)) (p 1));
  fixed : derives G (Services.fixed p);
  fees : derives G (Bank.fees p (p 30));
  widths : derives G (Six.widths p);
  ready : derives G (Bank.ready p);
  paid : forall i, In i [5;7;9;11;13;15;17;24;27;29] -> le G (p i) next
}.

Definition judgment p (x:env) := CertificateLabels.paired (p 18) (p 19) (p 0) (p 1)
 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7).

Local Lemma width_price G t : le G t (Supply.price t).
Proof.
 eapply transitive; [|exact (ArithmeticTermTowerBounds.increasing 1 G _)].
 unfold Supply.price, ArithmeticFiniteSetActions.capacity.
 eapply right_equality; [apply ArithmeticWorkerBodyCut.two_times|].
 eapply transitive; [apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right].
Qed.

Local Lemma bill_rename f mid : rn f (Tables.bill mid) = Tables.bill (rn f mid).
Proof. unfold Tables.bill, Supply.price, Room.marks, ArithmeticFiniteSetActions.capacity.
 cbn [rename_term]; rewrite ArithmeticTermTowerBounds.iterate_rename; reflexivity. Qed.

Theorem from_window G ht M b T i v next x Z
 (tower : derives G (ArithmeticTowerSyntax.segment ht M b T))
 (fits : le G (Reserve.following i) ht)
 (first : derives G (digit T b i v))
 (last : derives G (digit T b (Reserve.following i) next))
 (source : derives G (Packet.result (Children.width v)
   (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)))
 (use : forall J f, ArithmeticSourceModelWitnesses.extends G J f -> forall p,
    bank J p (rn f next) -> derives J (judgment p (act f x)) ->
    derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply (Reserve.with_middle _ _ _ _ _ _ _ _ _ tower fits first last).
 intros J f m mid _ first_fee last_fee.
 pose proof (m _ source) as src; rewrite Packet.result_ren in src.
 unfold Children.width in src; rewrite ArithmeticTermTowerBounds.iterate_rename in src.
 eapply (Packet.use _ _ _ _ _ _ _ _ _ _ _ src).
 intros I g l P H K _ _ _ raw six labels row.
 pose (width := Children.width (rn f v)).
 assert (small : le I (rn g width) (rn g mid)).
 { exact (l _ (transitive _ _ _ _ (width_price J width) first_fee)). }
 eapply (Endpoint.allocate I (rn g mid) _ H _ P _ K _ small small raw six labels).
 intros A h lift R a trace.
 cbv zeta. intros tables old fixed0 fees0 widths0 ready0.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply (use A _ (Supply.join _ _ _ _ _ (Supply.join _ _ _ _ _ m l) lift)
   (Schedule.params (rn h (rn g mid)) (rn h (rn g width)) (rn h H)
    (rn h (rn g width)) (rn h P) (rn h (rn g width)) (rn h K) R a trace)).
 - constructor; try assumption. intros j stored.
   eapply transitive; [exact (tables j stored)|].
   change (le J (Tables.bill mid) (rn f next)) in last_fee.
   pose proof (lift _ (l _ last_fee)) as upper.
   cbn [rename_formula] in upper; rewrite !bill_rename, !rename_term_comp in upper.
   now rewrite !rename_term_comp.
 - pose proof (lift _ row) as out; rewrite Result.pair_ren in out.
   unfold judgment, mapped. cbn [Schedule.params nth].
   repeat rewrite rename_term_comp in out. repeat rewrite rename_term_comp. exact out.
Qed.

Theorem run S (bind : Branch.access (Six.setup S)) (active : Six.operand S)
 G p next x (tables : bank G p next) (ambient : derives G (subst_formula p S))
 (old : derives G (TypingInduction.judgment p x)) : derives G (Invariant.goal p x).
Proof.
 eapply (Branch.run S bind active G p x (old_six _ _ _ tables) (fixed _ _ _ tables)); [|exact old].
 change (derives G (And (subst_formula p (Bank.ready Var))
   (And (subst_formula p (Six.widths Var)) (subst_formula p S)))).
 rewrite Bank.ready_sub, Six.widths_sub.
 exact (and_intro _ _ _ (ready _ _ _ tables) (and_intro _ _ _ (widths _ _ _ tables) ambient)).
Qed.
Print Assumptions from_window.
Print Assumptions run.
