(** Ground readback for an arbitrary original witness and the full accepted
    predicate language, at any fixed margin and axiom stage. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics
 HSetoidSemantics HSetoidScopedSemantics HFullNatGraphs HFiniteMarginSemantics FullNATInterpretation.
From AppendixA Require FiniteModel.
From CutTransfer Require Ground Transfer.
From EqualityPatterns Require Ordinals FiniteTruth Countertuple.
From FiniteArithmetic Require Atoms GraphTable Boundary Quantifiers.
From Pi1Reflection Require Predicate.
From Pi1Reification Require Levels.
From Pi1Limits Require ReverseSeedLayers.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Section Level.
Variable k:nat.
Local Abbreviation M := (FiniteModel.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation slot := (GraphTable.slot k).
Local Abbreviation named := (GraphTable.named k).
Theorem tested : GraphTable.test k=true.
Proof.
 assert(rows:forall x y z o,x<=k->y<=k->z<=k->GraphTable.row k o x y z=true).
 { intros x y z o hx hy hz. unfold GraphTable.row. apply Bool.eqb_true_iff.
   apply Bool.eq_true_iff_eq. rewrite GraphTable.exact,Nat.eqb_eq.
   change (hs_template_denote M(GraphTable.args o(slot x)(slot y)(slot z))(GraphTable.template o) <->
      GraphTable.value o x y=z).
   assert(output:forall v,name(slot z)v <-> v=z).
   { intro v;unfold Atoms.names;rewrite (named z hz);split;[intro eq;apply Ordinals.ordinal_inj;now symmetry|intros ->;reflexivity]. }
   destruct o;[apply (iff_trans(ReverseSeedLayers.add k x y _ _ _ (named x hx) (named y hy)))|
               apply (iff_trans(ReverseSeedLayers.product k x y _ _ _ (named x hx) (named y hy)))|
               apply (iff_trans(ReverseSeedLayers.power k x _ _ (named x hx)))];apply output. }
 unfold GraphTable.test,GraphTable.through;apply forallb_forall;intros x hx;
 apply forallb_forall;intros y hy;apply forallb_forall;intros z hz;apply forallb_forall;intros o _.
 apply in_seq in hx,hy,hz;apply rows;lia.
Qed.
End Level.

Theorem accurate k m q (bd:bounded q)(wf:formula_wf TPred q=true): Quantifiers.accurate k m q.
Proof. exact(Boundary.checked k m q (tested k) bd wf). Qed.

Theorem tuple m b xs q (bd:bounded q)(wf:formula_wf TPred q=true)(sc:scoped(length xs)q=true)
 (term:Transfer.closed_at(Transfer.classifier(Ground.sentence xs q)m b)):
 predicate_arithmetic_denote(Ground.assignment xs)q.
Proof.
 destruct(Predicate.characteristic q (Ground.assignment xs))eqn:value;[now apply(proj1(Predicate.correct q bd _))|].
 exfalso. apply(Quantifiers.from_row m xs q (accurate _ m q bd wf) sc);[|exact(@FiniteTruth.every_level _ m b term _)].
 intro yes;apply(proj2(Predicate.correct q bd _)) in yes;congruence.
Qed.

Theorem truth phi (ok:pi1_pred_sentenceb phi=true) m b
 (term:Transfer.closed_at(Transfer.classifier phi m b)):Levels.truth phi.
Proof.
 destruct(hfm_accepted_decompose phi ok)as(n & q & pos & -> & bd & wf & sc).
 apply Levels.all_inputs;[exact sc|];intros xs len.
 apply(tuple m b xs q bd wf);[now rewrite len|unfold Ground.sentence;now rewrite len].
Qed.
Print Assumptions tested.
Print Assumptions accurate.
Print Assumptions tuple.
Print Assumptions truth.
