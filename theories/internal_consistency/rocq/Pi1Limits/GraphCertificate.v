(** One closed H proof calibrates all three arithmetic graphs. Five slots
    hold the two inputs, the output, and two distinct natural tags. The
    calibration is independent of every subsequent EA formula and proof. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
 HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HSetoidRankCore
 HFullNatGraphs HSetoidCardinalOperations HFullNatCardinalComparison HNativeFullNatSuppliers
 HFiniteMarginSemantics HFiniteMarginConsequence HModelCompleteness HModelCompactness.
Unset Implicit Arguments.

Definition comparisons := Imp (Not (Eq (Var 3) (Var 4)))
 (And (Iff h_full_nat_exp_template hcs_exponent_template)
  (And (Iff h_full_nat_add_template hcs_addition_template)
       (Iff h_full_nat_mul_template hcs_multiplication_template))).
Definition sentence n := hfm_prefix 5 (Imp (hfm_witnesses 5 n) comparisons).
Definition certificate := exists n, Provable TH (sentence n).

Lemma language : formula_wf TH comparisons=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scope : scoped 5 comparisons=true.
Proof. vm_compute;reflexivity. Qed.
Lemma domains k n : scoped k (hfm_witnesses k n)=true.
Proof.
 induction k as [|k ih];[reflexivity|].
 cbn [hfm_witnesses And scoped];rewrite andb_true_iff;split.
 - eapply scoped_mono;[|exact ih];lia.
 - apply scoped_instantiate1;[apply h_nat_minus_template_scoped|].
   cbn [scoped_term];apply Nat.ltb_lt;lia.
Qed.
Lemma shaped n : formula_wf TH (sentence n)=true /\ closed(sentence n)=true.
Proof.
 split.
 - change ((formula_wf TH(hfm_witnesses 5 n) && formula_wf TH comparisons)=true).
   now rewrite hfm_witnesses_language,language.
 - change ((scoped 5 (hfm_witnesses 5 n) && scoped 5 comparisons)=true).
   now rewrite domains,scope.
Qed.

Lemma ordinal_agreement (classic:h_classical) M (hm:hs_model M) (v:hs_valuation M)
 (deep:forall i,i<5->hss_core_nat M(v i)) : hs_formula_denote M v comparisons.
Proof.
 unfold comparisons;intro apart.
 rewrite (hss_denote_and M classic),(hss_denote_and M classic),!(hss_denote_iff M classic).
 rewrite (hcs_exponent_template_denote M classic),(hcs_addition_template_denote M classic),
    (hcs_multiplication_template_denote M classic).
 assert (l:hss_rank_core M (v 3)) by (apply(hfg_nat_core M classic hm),deep;lia).
 assert (r:hss_rank_core M (v 4)) by (apply(hfg_nat_core M classic hm),deep;lia).
 assert (a:=deep 0 ltac:(lia));assert(b:=deep 1 ltac:(lia));assert(c:=deep 2 ltac:(lia)).
 split;[|split].
 - transitivity (hfg_exp M(v 0)(v 1));[|exact(hfg_exp_cardinal M classic (hn_full_nat_add_laws classic) (hn_full_nat_exp_laws classic) hm _ _ _ _ l r apart a b)].
   apply(hs_formula_denote_ext_scoped M 2);[apply h_full_nat_exp_template_scoped|].
   intros [|[|i]] hi;try reflexivity;lia.
 - transitivity(hfg_add M(v 0)(v 1)(v 2));[|exact(hfg_add_cardinal M classic (hn_full_nat_add_laws classic) hm _ _ _ _ _ l r apart a b c)].
   apply(hs_formula_denote_ext_scoped M 3);[apply h_full_nat_add_template_scoped|].
   intros [|[|[|i]]] hi;try reflexivity;lia.
 - transitivity(hfg_mul M(v 0)(v 1)(v 2));[|exact(hfg_mul_cardinal M classic (hn_full_nat_add_laws classic) (hn_full_nat_mul_laws classic) hm _ _ _ _ _ l r apart a b c)].
   apply(hs_formula_denote_ext_scoped M 3);[apply h_full_nat_mul_template_scoped|].
   intros [|[|[|i]]] hi;try reflexivity;lia.
Qed.

Theorem classical_certificate (classic:h_classical) : certificate.
Proof.
 apply classic;intro none.
 assert (bad:forall n,exists M,hs_model M /\ exists v:hs_valuation M,
  hs_formula_denote M v (Not comparisons) /\ forall j,j<=n -> hs_formula_denote M v (hfm_witnesses 5 j)).
 { intro n;apply classic;intro never. apply none;exists n.
   apply(@h_model_semantic_completeness classic (sentence n)(proj1(shaped n))(proj2(shaped n))).
   intros M hm rho v4 v3 v2 v1 v0;set(v:=hs_extend M v0 (hs_extend M v1 (hs_extend M v2 (hs_extend M v3 (hs_extend M v4 rho))))).
   change(hs_formula_denote M v(hfm_witnesses 5 n)->hs_formula_denote M v comparisons).
   intro guard;apply classic;intro no;apply never;exists M;split;[exact hm|exists v;split;[exact no|]].
   intros j le;apply(proj2(hfm_witnesses_denote M classic hm 5 j v));intros i hi.
   eapply(hfm_margin_mono M classic);[exact hm|exact le|exact(proj1(hfm_witnesses_denote M classic hm 5 n v)guard i hi)]. }
 destruct(@h_model_compactness_with_fixed_formula classic (Not comparisons)(hfm_witnesses 5)
    language (hfm_witnesses_language 5) bad)as[M[hm[v [no all]]]].
 apply no,ordinal_agreement;[exact classic|exact hm|].
 intros i hi;split.
 - exact(proj1(proj1(hfm_witnesses_denote M classic hm 5 0 v)(all 0)i hi)).
 - intro n;exact(proj2(proj1(hfm_witnesses_denote M classic hm 5 n v)(all n)i hi)).
Qed.
Print Assumptions classical_certificate.
