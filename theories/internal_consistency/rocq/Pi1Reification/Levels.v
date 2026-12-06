(** What testing the standard finite H diagrams decides in the limit. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories ArithmeticSemantics EAInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore HStandardNumerals
  HInterpretation HFullNatGraphs FullNATInterpretation HFiniteMarginSemantics
  HFiniteMarginConsequence HSmallDomain HNativeFullNatSuppliers.
From AppendixA Require FiniteModel FiniteCodes.
From FiniteReflection Require Diagram.
From CutTransfer Require Ground.
From Pi1Reflection Require StandardPart.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.

Definition truth phi := forall rho, predicate_arithmetic_denote rho phi.
Definition level phi m k := Diagram.T.den k 0 (full_nat_translation m phi).

(** A bounded matrix can be transported between two nested margins after
    anchoring the irrelevant valuation tail inside the smaller domain. *)
Theorem narrow M (classic:h_classical) (model:hs_model M) phi
    (syntax:pi1_pred_sentenceb phi=true) m r (leq:m<=r) rho :
 hs_formula_denote M rho (full_nat_translation m phi) ->
 hs_formula_denote M rho (full_nat_translation r phi).
Proof.
 destruct (hfm_accepted_decompose phi syntax) as (n & q & pos & -> & bd & wf & sc).
 unfold full_nat_translation,full_nat_interpretation. rewrite !(@hfm_translation_denote M classic).
 rewrite !hfm_prefix_denote. intros all tau inside tail.
 pose (gamma:=hfm_anchor_valuation M n tau).
 assert (hr:forall i,hfm_margin M r (gamma i)) by
   (apply hfm_anchor_domain;assumption).
 assert (hm:forall i,hfm_margin M m (gamma i)) by
   (intro i;exact(hfm_margin_mono M classic model m r _ leq (hr i))).
 assert (old:hfm_denote M (full_nat_interpretation 0) (hfm_margin M m) tau q).
 { apply all;[intros i hi;exact(hfm_margin_mono M classic model m r _ leq (inside i hi))|exact tail]. }
 pose (agree:=hfm_anchor_agrees M n tau).
 apply (proj1(hfm_denote_ext_scoped M _ (hfm_margin M r) q n gamma tau
   (full_nat_interpretation_scoped 0) sc agree)).
 apply (proj2(hfm_bounded_absolute M classic _ _ _ _ q
   (hfm_margin_downward M classic model r) bd wf gamma hr)).
 apply (proj1(hfm_bounded_absolute M classic _ _ _ _ q
   (hfm_margin_downward M classic model m) bd wf gamma hm)).
 exact (proj2(hfm_denote_ext_scoped M _ _ q n gamma tau
   (full_nat_interpretation_scoped 0) sc agree) old).
Qed.

Lemma numeral_fits k n : forall x, hsn_numeral (FiniteModel.model k) n x ->
 n<=FiniteModel.val k x.
Proof.
 induction n as [|n ih];intros x h;[lia|].
 destruct h as [y [old step]]. specialize (ih y old).
 pose proof (hss_successor_member _ (FiniteModel.base_model k) y x step) as member.
 pose proof (FiniteCodes.member_smaller _ _ member). lia.
Qed.

Lemma finite_missing k :
 ~exists x,hsn_numeral (FiniteModel.model k) (FiniteCodes.tower (S k)) x.
Proof.
 intros [x hx]. pose proof (numeral_fits k _ x hx).
 pose proof (FiniteModel.bound k x). lia.
Qed.

Theorem small_domain (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
    (standard:truth phi) M (model:hs_model M) bound
    (missing:~exists x,hsn_numeral M bound x) m rho :
 hs_formula_denote M rho (full_nat_translation m phi).
Proof.
 apply (narrow M classic model phi syntax 0 m (Nat.le_0_l m)).
 exact (hsd_small_domain_truth M classic model (hn_full_nat_add_laws classic)
   (hn_full_nat_mul_laws classic) (hn_full_nat_exp_laws classic) bound phi
   missing syntax standard rho).
Qed.

Lemma matrix_at n q (sc:scoped n q=true) rho tau
    (agree:forall i,i<n->rho i=tau i):
 predicate_arithmetic_denote rho q <-> predicate_arithmetic_denote tau q.
Proof.
 rewrite <-!StandardPart.standard.
 pose (clip:=fun i=>if i <? n then Var i else zero).
 assert (same:subst clip (StandardPart.flat q)=StandardPart.flat q).
 { rewrite <-(subst_id (StandardPart.flat q)) at 2.
   apply (subst_ext_scoped n);[intros i hi;unfold clip;now rewrite (proj2(Nat.ltb_lt i n) hi)|exact(StandardPart.scope _ _ sc)]. }
 rewrite <-same,!formula_denote_subst. apply formula_denote_ext.
 intro i;unfold clip;destruct (i <? n) eqn:E;[apply agree,Nat.ltb_lt,E|reflexivity].
Qed.

Lemma all_inputs n q (sc:scoped n q=true):
 (forall xs,length xs=n->predicate_arithmetic_denote (Ground.assignment xs) q) ->
 truth (hfm_prefix n q).
Proof.
 intro test.
 assert (each:forall rho,predicate_arithmetic_denote rho q).
 { intro rho. pose (xs:=map (fun i=>N.to_nat(rho i)) (seq 0 n)).
   assert (len:length xs=n) by (unfold xs;rewrite length_map,length_seq;reflexivity).
   enough (agree:forall i,i<n->Ground.assignment xs i=rho i) by
     exact(proj1(matrix_at n q sc _ _ agree)(test xs len)).
   intros i hi. unfold Ground.assignment,xs.
   rewrite (nth_indep _ _ (N.to_nat(rho 0))) by (rewrite length_map,length_seq;exact hi).
   change (N.of_nat(nth i (map (fun i=>N.to_nat(rho i)) (seq 0 n))
                        ((fun i=>N.to_nat(rho i)) 0))=rho i).
   rewrite map_nth,seq_nth by exact hi. apply N2Nat.id. }
 clear sc test. induction n;[exact each|].
 intros rho x;apply IHn.
Qed.

(** Even a cofinal subsequence suffices. For a countertuple, use an enlarged
    margin so Ground.falsifies lands at the very level supplied by the test. *)
Theorem cofinal_truth (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true) m :
 (forall lower,exists k,lower<=k /\ level phi m k) <-> truth phi.
Proof.
 split.
 - intros tested. destruct (hfm_accepted_decompose phi syntax) as (n & q & pos & shape & bd & wf & sc).
   rewrite shape. apply all_inputs;[exact sc|]. intros xs len. apply classic;intro bad.
   destruct (tested (Ground.largest xs+m)) as [k [enough passes]].
   pose (r:=k-Ground.largest xs).
   pose proof(narrow _ classic (FiniteModel.base_model k) phi syntax m r ltac:(unfold r;lia)
                _ passes) as at_r.
   assert (target:phi=Ground.sentence xs q) by (unfold Ground.sentence;now rewrite len).
   rewrite target in at_r.
   apply (@Ground.falsifies classic r xs q bd wf ltac:(now rewrite len) bad).
   replace (Ground.largest xs+r) with k by (unfold r;lia). exact at_r.
 - intros h lower. exists lower;split;[lia|].
   exact (small_domain classic phi syntax h _ (FiniteModel.base_model lower)
     _ (finite_missing lower) m _).
Qed.
Print Assumptions narrow.
Print Assumptions finite_missing.
Print Assumptions cofinal_truth.
