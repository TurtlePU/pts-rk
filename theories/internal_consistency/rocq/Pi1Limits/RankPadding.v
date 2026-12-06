(** Unary elementary padding.  The unpadded counterproof is decoded by a
    bounded quantifier.  For stride four the padded code is exactly 10*p. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas SuperexponentialCut EAInterpretation
 EARelationalSemantics EARelationalModelLaws EARelationalRecurrences EANativeModelLaws
 EANativeOrder EANativeAddition EANativeCodingSyntax EANativeTowerSemantics EAAckermannNumerals
 EASumAdditionLaws EASumMultiplicationLaws EASumSemantics EACutSumSemantics
 EANativeCutSum EADoubleCutDownward.
From Pi1Limits Require RankIteration.
From Pi1Reification Require Cuts.
Unset Implicit Arguments.

Fixpoint coefficient k := match k with 0=>zero | S j=>succ(coefficient j) end.
Definition height k t := add (mul (coefficient k) t) t.
Definition pad k t := add (height k t) (height k t).
Definition skip i := match i with 0=>0 | S j=>S(S j) end.
Definition padded k bad := bounded_exists (Var 0)
 (And (Eq (Var 1)(pad k (Var 0))) (ren skip bad)).

Lemma syntax k bad (bd:delta0b TEA bad=true)(sc:scoped 1 bad=true):
 delta0b TEA (padded k bad)=true /\ scoped 1(padded k bad)=true.
Proof.
 destruct (proj1(delta0b_correct TEA _) bd) as [wf body].
 assert (kw:term_wf TEA(coefficient k)=true) by (induction k;cbn;auto).
 assert (ks:scoped_term 2(coefficient k)=true) by (induction k;cbn;auto).
 split.
 - apply delta0b_correct;split.
   + apply bounded_exists_language;[reflexivity|]. unfold And,pad,height.
     cbn [formula_wf term_wf add mul]. now rewrite formula_wf_ren,wf,kw.
   + apply bounded_exists_bounded,arithmetic_bounded_and;[constructor|now apply bounded_ren].
 - apply bounded_exists_scoped;[reflexivity|].
   assert (sr:scoped 2(ren skip bad)=true) by
    (apply (scoped_ren 1 2 skip bad);[intros [|i] hi;cbn;lia|exact sc]).
   unfold And,pad,height;cbn [scoped scoped_term add mul]. now rewrite sr,ks.
Qed.

Definition figures M stride p k j n y := eaa_index_value M stride k /\
 er_multiplication M k p j /\ er_addition M j p n /\ er_addition M n n y.

Section Pad.
Context (M:ea_rel_structure) (classic:forall P:Prop, ~~P -> P) (HM:er_model M).
Let A:=er_model_algebra M HM.

Lemma total k p : exists a j n y, figures M k p a j n y.
Proof.
 destruct(eaa_index_value_total M HM k) as [a ha].
 destruct(er_binary_total M A 1 a p) as [j prod].
 destruct(er_binary_total M A 0 j p) as [n sum].
 destruct(er_binary_total M A 0 n n) as [y dbl].
 exists a,j,n,y;repeat split;assumption.
Qed.

Lemma value stride p k j n y rho t (ht:er_term_denote M rho t p)
 (data:figures M stride p k j n y): er_term_denote M rho (pad stride t) y.
Proof.
 destruct data as [digit [prod [sum dbl]]].
 assert (num:er_term_denote M rho (coefficient stride) k).
 { clear -digit. revert k digit;induction stride;intros k digit;[exact digit|].
   destruct digit as [a [ha hs]]. exact(er_fn1_eval M rho 0 _ a k (IHstride a ha) hs). }
 pose proof(er_fn2_eval M rho 1 _ _ k p j num ht prod) as mult.
 pose proof(er_fn2_eval M rho 0 _ _ j p n mult ht sum) as h.
 exact(er_fn2_eval M rho 0 _ _ n n y h h dbl).
Qed.

Lemma decode stride bad y rho :
 er_formula_denote M (er_extend M y rho) (padded stride bad) <->
 exists p k j n, figures M stride p k j n y /\ er_formula_denote M (er_extend M p rho) bad.
Proof.
 set(tau:=er_extend M y rho). unfold padded.
 rewrite (enc_bounded_exists_denote M classic A tau (Var 0) _ y (er_var_eval M A tau 0)).
 assert (test:forall p, er_formula_denote M (er_extend M p tau)(ren skip bad) <->
       er_formula_denote M (er_extend M p rho) bad).
 { intro p;rewrite (er_formula_denote_ren M A);apply er_formula_valuation_proper;[exact A|].
   intros [|i];apply er_eq_refl,A. }
 split.
 - intros [p [_ rest]]. apply (proj1(er_and_denote M classic _ _ _)) in rest as [eq seen].
   destruct(total stride p) as (k & j & n & y' & graph).
   apply (proj1(er_eq_values M A (er_extend M p tau) _ _ y y' (er_var_eval M A _ 1)
      (value stride p k j n y' _ _ (er_var_eval M A _ 0) graph))) in eq.
   destruct graph as [digit [prod [sum dbl]]]. exists p,k,j,n;split;[|now apply test].
   repeat split;try assumption. apply (proj2(er_binary_proper M A 0 n n n n y y'
      (er_eq_refl M A n)(er_eq_refl M A n)eq));exact dbl.
 - intros (p & k & j & n & graph & seen). exists p;split.
   + destruct graph as [_ [_ [sum dbl]]]. exact(ean_order_transitive M classic HM p n y
       (proj2(eas_add_bounds M classic HM j p n sum))(proj1(eas_add_bounds M classic HM n n y dbl))).
   + apply (proj2(er_and_denote M classic _ _ _));split;[|now apply test].
     apply (proj2(er_eq_values M A (er_extend M p tau) _ _ y y (er_var_eval M A _ 1)
        (value stride p k j n y _ _ (er_var_eval M A _ 0) graph))),er_eq_refl,A.
Qed.

Lemma tower_on_half two n y (twice:er_addition M n n y)
 (inside:eas_domain M (Cuts.domain two) y) : exists top,ent_bounded_tower M n top.
Proof.
 apply (proj1(ent_superexp_denote M classic HM (fun _=>n) (Var 0) n (er_var_eval M A _ 0))).
 apply (proj2(eas_superexp_value M A (fun _=>n) (Var 0) n (er_var_eval M A _ 0))).
 destruct two.
 - destruct (proj1(eanc_double_cut_denote M classic A y) inside) as [r [half ok]].
   exact (eas_superexp_downward M classic HM n r ok
     (ecd_half_monotone M classic HM y y n r (ean_order_reflexive M classic HM y) (or_introl twice) half)).
 - exact (eas_superexp_downward M classic HM n y inside (proj1(eas_add_bounds M classic HM n n y twice))).
Qed.

(** The row records a rank ceiling, so [start] may generally initialize it
    at the code itself. The interface also accepts a smaller computed rank. *)
Theorem from_cut stride check bad (bd:delta0b TEA check=true) two y rho
 (inside:eas_domain M (Cuts.domain two)y)
 (counter:er_formula_denote M (er_extend M y rho)(padded stride bad))
 (start:forall p, er_formula_denote M (er_extend M p rho) bad ->
      exists r,er_order M r p /\ RankIteration.row M check rho r p)
 (reduce:RankIteration.one_rank M check rho stride) z (zero:er_zero M z):
 exists n top q, er_addition M n n y /\ ent_bounded_tower M n top /\
    er_order M q top /\ RankIteration.row M check rho z q.
Proof.
 destruct (proj1(decode stride bad y rho) counter) as (p & k & j & n & [digit [prod [sum dbl]]] & seen).
 destruct (start p seen) as [r [fit typing]].
 destruct (tower_on_half two n y dbl inside) as [v trace].
 destruct (er_binary_total M A 1 k r) as [jr pr].
 destruct (er_binary_total M A 0 jr p) as [nr sr].
 assert (jj:er_order M jr j) by
  (apply (eas_mul_monotone M classic HM r p k jr j fit);
   apply (proj1(eas_mul_commutative M classic HM _ _ _));assumption).
 assert (nn:er_order M nr n).
 { apply (proj1(eas_add_order M classic HM p jr nr j n
       (ean_add_commutative M classic HM jr p nr sr)(ean_add_commutative M classic HM j p n sum))).
   exact jj. }
 destruct (RankIteration.normalize M classic HM check rho bd stride k r p jr nr n v z
     digit pr sr nn trace zero typing reduce) as [q [fitq done]].
 exists n,v,q;auto.
Qed.
End Pad.

Print Assumptions decode.
Print Assumptions tower_on_half.
Print Assumptions from_cut.
