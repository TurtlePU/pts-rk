(** Any standard countertuple to the bounded matrix refutes every axiom
    stage, also at positive NAT margins. Inputs are in de Bruijn order. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require DirectRCommonCodes.
From Hw Require Import Theories EAInterpretation HSetSemantics HSetoidSemantics
  HSetoidFacts HStandardNumerals HFiniteMarginSemantics HSmallDomain
  HNativeFullNatSuppliers HFullNatGraphs FullNATInterpretation.
From AppendixA Require FiniteModel FiniteCodes.
From FiniteReflection Require Trace Diagram.
From CutTransfer Require Transfer.
Import ListNotations.
Local Open Scope nat_scope.

Module M := AppendixA.FiniteModel.

Lemma room_for_margin k m : forall i (fit : i <= k), i + m <= k ->
  hss_rank_margin (M.model k) m (M.ordinal_element k i fit).
Proof.
  induction m as [|m ih]; intros i fit room; [reflexivity|].
  assert (next : S i <= k) by lia.
  exists (M.ordinal_element k (S i) next); split.
  - apply FiniteCodes.ordinal_succ; now left.
  - apply ih; lia.
Qed.

Definition largest (xs : list nat) := fold_right Nat.max 0 xs.
Lemma fits xs i : nth i xs 0 <= largest xs.
Proof.
  revert i; induction xs as [|x xs rest]; intros [|i]; simpl; try lia.
  change (nth i xs 0 <= Nat.max x (largest xs)); specialize (rest i); lia.
Qed.
Definition assignment (xs : list nat) i := N.of_nat (nth i xs 0).
Definition sentence xs matrix := hfm_prefix (length (xs : list nat)) matrix.

Theorem falsifies (classic : h_classical) m xs q
    (bounds : bounded q) (language : formula_wf TPred q = true)
    (scope : Hw.Syntax.scoped (length xs) q = true)
    (counter : ~ predicate_arithmetic_denote (assignment xs) q) :
    ~ Diagram.T.den (largest xs + m) 0 (full_nat_translation m (sentence xs q)).
Proof.
  set (k := largest xs + m). pose (world := M.model k).
  assert (fit : forall i, nth i xs 0 <= k) by (intro i; unfold k; pose proof (fits xs i); lia).
  pose (tuple := fun i => M.ordinal_element k (nth i xs 0) (fit i)).
  pose (base := fun _ : nat => M.ordinal_element k 0 (Nat.le_0_l k)).
  pose (hm := M.base_model k).
  assert (named : forall i, hsn_numeral world (N.to_nat (assignment xs i)) (tuple i)).
  { intros i; unfold assignment; rewrite Nat2N.id; apply Trace.ordinal_name; exact classic. }
  assert (natural : forall i, hss_nat world (tuple i)).
  { intro i; exact (hsn_numeral_natural world classic hm _ _ (named i)). }
  assert (room : forall i, hfm_margin world m (tuple i)).
  { intros i; split; [apply natural|]. apply room_for_margin. unfold k; pose proof (fits xs i); lia. }
  assert (closed : Hw.Syntax.scoped 0 (full_nat_translation m (sentence xs q)) = true).
  { apply full_nat_translation_scoped; unfold sentence; rewrite (proj2 (hfm_prefix_shape _ _) 0), Nat.add_0_r; exact scope. }
  intro yes. apply counter.
  assert (at_base : hs_formula_denote world base (full_nat_translation m (sentence xs q))).
  { exact (proj1 (hfm_h_ext_scoped world _ 0 _ base closed (fun i h => False_rect _ (Nat.nlt_0_r i h))) yes). }
  apply (proj1 (hfm_translation_denote world classic m _ _ _ _ _)) in at_base.
  assert (tail : forall i, tuple (length xs + i) = base i).
  { intro i; apply M.ext; change (FiniteCodes.ordinal (nth (length xs+i) xs 0) = FiniteCodes.ordinal 0).
    rewrite nth_overflow by lia; reflexivity. }
  pose proof (proj1 (hfm_prefix_denote world _ _ _ _ _) at_base tuple
                 (fun i _ => room i) tail) as body.
  pose proof (proj1 (hfm_bounded_absolute world classic _ _ _ _ q
                  (hfm_margin_downward world classic hm m) bounds language tuple room) body) as unrestricted.
  apply (proj1 (hsd_bounded_correspondence world classic hm
     (hn_full_nat_add_laws classic) (hn_full_nat_mul_laws classic) (hn_full_nat_exp_laws classic)
     q bounds language tuple _ named)).
  apply (proj1 (hsd_denote_domain world (hsd_interpretation 0) _ _ q
    (fun x => conj (@proj1 _ _) (fun h => conj h (hs_model_reflexive world hm x))) tuple)).
  exact (proj2 (hfm_bounded_absolute world classic _ _ _ (hfm_margin world 0) q
    (hfm_margin_downward world classic hm 0) bounds language tuple
      (fun i => conj (natural i) (hs_model_reflexive world hm (tuple i)))) unrestricted).
Qed.

Definition refuter classic m b xs q bounds language scope counter :
  Transfer.closed_at (DirectRCommonCodes.CommonCodes.Arrow
    (Transfer.classifier (sentence xs q) m b) DirectRCommonCodes.CommonCodes.Bottom) :=
  @Transfer.refute b _ _ (@falsifies classic m xs q bounds language scope counter).

Print Assumptions falsifies.
Print Assumptions refuter.

From Interpretation_of_R Require DirectRStructural.

Theorem application classic m b xs q bounds language scope counter t
  (accepted : @typ nat RankSorts 0 ε t (Transfer.classifier (sentence xs q) m b)) :
  @typ nat RankSorts 0 ε (app (proj1_sig (@refuter classic m b xs q bounds language scope counter)) t)
    DirectRCommonCodes.CommonCodes.Bottom.
Proof.
  eapply DirectRStructural.Structural.arrow_application;
    [exact (proj2_sig (@refuter classic m b xs q bounds language scope counter))|exact accepted].
Qed.
Print Assumptions application.
