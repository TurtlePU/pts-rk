(** Read the source and pass schedule in the same tower that starts above
    the original checker's carrier. The 814-level source blocks use the
    binary length of the very certificate that supplies the root judgment. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticProductComparison
 ArithmeticRawExponentBudget ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticHalvingDeductions ArithmeticDomainSyntax ArithmeticCutTreeBudget ArithmeticCutCubicHeight ArithmeticTraceCutWorkspace ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticWorkerBodyRows ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCallSyntax.
From ManuscriptPassSize Require StageBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation segment := ArithmeticTowerSyntax.segment.
Local Abbreviation rn := rename_term.

Definition source_levels l := Mul (numeral 814) l.
Definition after_source l := StageBudget.last (source_levels l) StageBudget.rate (StageBudget.slots l) (Exp (numeral 13)).
Definition frame W l h M b T i v := And (segment h M b T) (And (digit T b i v)
 (And (Le W v) (Le (Add i (after_source l)) h))).

Lemma frame_ren W l h M b T i v f : rename_formula f (frame W l h M b T i v) =
 frame (rn f W) (rn f l) (rn f h) (rn f M) (rn f b) (rn f T) (rn f i) (rn f v).
Proof.
 unfold frame; cbn [rename_formula rename_term].
 rewrite ArithmeticTowerRowSyntax.segment_rename,ArithmeticBoundedDigitSubstitution.bounded_digit_rename. reflexivity.
Qed.

Lemma source_room G l : derives G (Le (source_levels l) (StageBudget.initial l)).
Proof.
 apply ArithmeticProductComparison.monotone.
 - eapply right_equality; [apply symmetry,ArithmeticNumeralExponent.power|].
   apply ArithmeticNumeralDeductions.order. change (814 <= 2048). lia.
 - eapply transitive; [apply successor_right,reflexive|].
   apply ArithmeticRawExponentBudget.factor_right,ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.

Lemma total_room G l (large : derives G (Le (numeral 2) (Succ l))) :
 derives G (Le (after_source l) (ArithmeticCutCubicHeight.height l)).
Proof. apply StageBudget.fits; [exact large|apply source_room|apply reflexive|apply reflexive|apply reflexive]. Qed.

Lemma from_reserve G W l h M b T Z (sg : derives G (segment h M b T))
 (large : derives G (Le (numeral 2) (Succ l)))
 (reserved : derives G (ArithmeticTraceCutWorkspace.reserve W l h M b T))
 (use : forall J f, extends G J f -> forall i v, derives J (frame (rn f W) (rn f l)
   (rn f h) (rn f M) (rn f b) (rn f T) i v) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact reserved|].
 match goal with |-derives (?F::?C) _ => pose (r:=here C F); pose (f:=under_binder G F) end.
 eapply ex_elim; [exact (and_right _ _ _ (and_right _ _ _ r))|].
 match goal with |-derives (?F::?C) _ => pose (v:=here C F); lazymatch type of r with derives ?old _ => pose (g:=under_binder old F) end end.
 unfold shift_formula at 1; unfold shift_formula; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>S (S i)) _ (Var 1) (Var 0)).
 apply and_intro; [pose proof (g _ (f _ sg)) as Sg; rewrite !ArithmeticTowerRowSyntax.segment_rename,!rename_term_comp in Sg;exact Sg|].
 apply and_intro; [rewrite <-(rename_term_comp T S S),<-(rename_term_comp b S S);exact (and_left _ _ _ (and_right _ _ _ v))|].
 apply and_intro; [rewrite <-(rename_term_comp W S S);exact (and_right _ _ _ (and_right _ _ _ v))|].
 eapply transitive; [apply ArithmeticAdditionOrder.right_monotone,total_room;pose proof (g _ (f _ large)) as L;cbn [rename_formula rename_term] in L;rewrite !rename_term_comp in L;exact L|].
 rewrite <-(rename_term_comp h S S),<-(rename_term_comp l S S).
 exact (g _ (and_left _ _ _ (and_right _ _ _ r))).
 Unshelve. intros A D. pose proof (g _ (f _ D)) as P. now rewrite ArithmeticDomainSyntax.rename_formula_comp in P.
Qed.

Lemma fourth t : rn (fun i=>4+i) t = ArithmeticClauseFormula.up 3 (shift_term t).
Proof. unfold ArithmeticClauseFormula.up,shift_term;rewrite rename_term_comp;reflexivity. Qed.

Lemma open_segment G W l Z (paid : derives G (ArithmeticTraceCutWorkspace.funded W l))
 (use : forall J f, extends G J f -> forall h M b T,
   derives J (ArithmeticHalvingDeductions.half (rn f W) h) ->
   derives J (segment h M b T) ->
   derives J (ArithmeticTraceCutWorkspace.reserve (rn f W) (rn f l) h M b T) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact paid|].
 match goal with |-derives (?F::?C) _ => pose (f:=under_binder G F); pose (D:=and_right _ _ _ (here C F));pose (half0:=and_left _ _ _ (here C F)) end.
 eapply (ArithmeticQuantifierBlocks.eliminate_block 3); [|exact D].
 match goal with |-derives (?P::?C) _ => pose (s:=here C P);
   assert (g:extends G (P::C) (fun i=>4+i)) by
   (intros A d;apply under;pose proof (renaming _ _ (fun i=>3+i) (f _ d)) as K;rewrite ArithmeticDomainSyntax.rename_formula_comp in K;exact K) end.
 unfold ArithmeticQuantifierBlocks.raise,shift_formula; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use _ _ g (Var 3) (Var 2) (Var 1) (Var 0)).
 - rewrite (fourth W). apply under;exact (renaming _ _ (fun i=>3+i) half0).
 - exact (and_left _ _ _ s).
 - rewrite (fourth W),(fourth l);exact (and_right _ _ _ s).
Qed.

Theorem from_funded G W l Z (paid : derives G (ArithmeticTraceCutWorkspace.funded W l))
 (large : derives G (Le (numeral 2) (Succ l)))
 (use : forall J f, extends G J f -> forall h M b T i v,
   derives J (frame (rn f W) (rn f l) h M b T i v) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply open_segment;[exact paid|]. intros J f old h M b T half0 sg reserve.
 eapply from_reserve;[exact sg|exact (old _ large)|exact reserve|].
 intros K j step i v F. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>j(f i)) _ _ _ _ _ i v).
 rewrite !rename_term_comp in F. exact F.
 Unshelve. intros A d. pose proof (step _ (old _ d)) as P. now rewrite ArithmeticDomainSyntax.rename_formula_comp in P.
Qed.
Print Assumptions total_room.
Print Assumptions from_funded.
