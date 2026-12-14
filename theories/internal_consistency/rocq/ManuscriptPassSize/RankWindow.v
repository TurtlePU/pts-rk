(** The source-formation blocks and the reserve for uncompressed grades
    share one actual tower. Its first digit covers the checker itself. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticCheckerFacts ArithmeticTypedSourceTreeViews ArithmeticTraceCutWorkspace ArithmeticFundedSourceTrees
 ArithmeticHalvingDeductions ArithmeticHalvingOrder ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticTowerDigitGrowth ArithmeticWorkerBodyRows ArithmeticSourceModelWitnesses ArithmeticCutTreeBudget
 ArithmeticDomainSyntax ArithmeticCheckerArithmetization ArithmeticDoubleTowerDomain ArithmeticBoundedDigitSubstitution
 ArithmeticBoundedDigits.
From ManuscriptPassSize Require TraceWindow TraceRoot RankReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation half := ArithmeticHalvingDeductions.half.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation segment := ArithmeticTowerSyntax.segment.
Local Abbreviation root := ArithmeticTypedSourceTreeViews.root_point.

Definition fields W c l h M b T i v := And (segment h M b T)
 (And (digit T b i v) (And (Le W v) (Le (Add i (RankReserve.span l c)) h))).
Lemma fields_ren W c l h M b T i v f : rename_formula f (fields W c l h M b T i v) =
 fields (rn f W) (rn f c) (rn f l) (rn f h) (rn f M) (rn f b) (rn f T) (rn f i) (rn f v).
Proof.
 unfold fields;cbn [rename_formula rename_term];rewrite ArithmeticTowerRowSyntax.segment_rename,ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity.
Qed.
Lemma with_half G t Z (use : forall J f, extends G J f -> forall i, derives J (half (rn f t) i) ->
 derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact (all_elim G _ t (closed G _ ArithmeticHalvingDeductions.total_all))|].
 apply (use _ S (under_binder G _) (Var 0));eapply and_right;apply here.
Qed.

Lemma read G W c l h M b T i Z (sg : derives G (segment h M b T))
 (room : derives G (And (Le (Add i (RankReserve.span l c)) h) (Le W (Exp i))))
 (use : forall J f, extends G J f -> forall v, derives J (fields (rn f W) (rn f c) (rn f l)
   (rn f h) (rn f M) (rn f b) (rn f T) (rn f i) v) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 assert (pos : derives G (Le i h)) by
  (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply and_left;exact room]).
 pose proof (ArithmeticTowerDigitGrowth.lower _ _ _ _ _ _ sg pos) as growth.
 eapply with_digit;[exact sg|exact pos|]. intros J f v move small D.
 apply (use _ _ move v). apply and_intro;[rewrite <-ArithmeticTowerRowSyntax.segment_rename;exact(move _ sg)|].
 apply and_intro;[exact D|]. apply and_intro.
 - eapply transitive; [exact (move _ (and_right _ _ _ room))|].
   eapply ArithmeticWorkerBodyRows.observed;[rewrite <-ArithmeticWorkerBodyRows.above_rename;exact (move _ growth)|exact D].
 - exact (move _ (and_left _ _ _ room)).
Qed.

Lemma at_segment G W R p c t l h M b T Z (raw : derives G (model W R (Succ W)))
 (proof : derives G (root W R p c t l)) (trace : derives G (Le (Add p p) W))
 (high : derives G (half W h)) (sg : derives G (segment h M b T))
 (use : forall J f, extends G J f -> forall i v, derives J (fields (rn f W) (rn f c) (rn f l)
    (rn f h) (rn f M) (rn f b) (rn f T) i v) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply (with_half _ h);intros J f first i quarter.
 pose proof (first _ raw) as r;rewrite model_rename in r.
 pose proof (first _ proof) as p0;rewrite ArithmeticTypedSourceTreeViews.root_point_rename in p0.
 pose proof (first _ sg) as s;rewrite ArithmeticTowerRowSyntax.segment_rename in s.
 eapply read;[exact s|eapply RankReserve.positions;[exact r|exact p0|exact (first _ trace)|exact (first _ high)|exact quarter]|].
 intros K j more v F. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun k=>j(f k)) _ (rn j i) v);rewrite !rename_term_comp in F;exact F.
 Unshelve. intros A d;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (more _ (first _ d)).
Qed.

Definition input W R p c t l h M b T i v := And (model W R (Succ W))
 (And (root W R p c t l) (fields W c l h M b T i v)).
Theorem from_matrix G Z (cut : derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accept : derives G (embed ArithmeticCheckerArithmetization.A))
 (use : forall J f, extends G J f -> forall R c t l h M b T i v,
   derives J (input (rn f (Var 0)) R (rn f (Var 1)) c t l h M b T i v) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose proof (ArithmeticTraceCutWorkspace.trace_bound _ accept) as bound.
 eapply TraceRoot.with_root;[exact (ArithmeticFundedSourceTrees.actual _ cut accept)|].
 intros J f m R c t l raw proof funds.
 eapply TraceWindow.open_segment;[exact funds|]. intros K g n h M b T half0 sg reserve.
 pose proof (n _ raw) as r;rewrite model_rename in r. pose proof (n _ proof) as p0;rewrite ArithmeticTypedSourceTreeViews.root_point_rename in p0.
 eapply at_segment;[exact r|exact p0|exact (n _ (m _ bound))|exact half0|exact sg|].
 intros I j u i v F. rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun k=>j(g(f k))) _ (rn j (rn g R)) (rn j (rn g c)) (rn j (rn g t)) (rn j (rn g l)) (rn j h) (rn j M) (rn j b) (rn j T) i v).
 apply and_intro;[pose proof (u _ r) as raw0;rewrite model_rename in raw0;exact raw0|].
 apply and_intro;[pose proof (u _ p0) as root0;rewrite ArithmeticTypedSourceTreeViews.root_point_rename in root0;exact root0|exact F].
 Unshelve. intros A d. pose proof (u _ (n _ (m _ d))) as P;now rewrite !ArithmeticDomainSyntax.rename_formula_comp in P.
Qed.
Print Assumptions from_matrix.
