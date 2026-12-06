(** Any separation at the canonical classifier requires an actual parameter
    outside every standard initial segment of the ambient arithmetic model. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation HFiniteMarginSemantics
 HSetSemantics EARelationalSemantics EASumSemantics EAPredicateCut SuperexponentialCut
 EAAckermannNumerals EANativeFiniteSemantics EANativeOrder SumRelationalSemantics.
From Pi1Reflection Require Import Towers StandardPart.
From CutTransfer Require Ground Transfer.
Import ListNotations.
Unset Implicit Arguments.

Lemma list_of_names M n : forall rho:er_valuation M,
 (forall i,i<n->exists k,eaa_index_value M k(rho i))->
 exists xs,length xs=n /\ names M rho xs.
Proof.
 induction n as [|n ih];intros rho each.
 - exists [];split;[reflexivity|intros i hi;cbn in hi;lia].
 - destruct(each 0 ltac:(lia))as [x first].
   destruct(ih (fun i=>rho(S i)) ltac:(intros i hi;apply each;lia))as [xs [len tail]].
   exists(x::xs);split;[cbn;congruence|]. intros [|i] hi;[exact first|].
   cbn in hi;apply tail;lia.
Qed.
Definition above_all M (x:er_carrier M) :=
 forall k y,eaa_index_value M k y-> er_order M y x /\ ~er_order M x y.

Theorem bad_parameter M (classic:h_classical)(HM:er_model M) arity q rho
 (bp:bounded q)(wf:formula_wf TPred q=true)(sc:scoped arity q=true)
 (inside:epn_values_in M(eas_domain M superexp_cut_template)arity rho)
 (bad:~sum_rel_denote M(eas_domain M superexp_cut_template)rho q)
 m b (term:Transfer.closed_at(Transfer.classifier(hfm_prefix arity q)m b)):
 exists i,i<arity /\ above_all M(rho i).
Proof.
 apply classic;intro none.
 assert(each:forall i,i<arity->exists k,eaa_index_value M k(rho i)).
 { intros i hi;apply classic;intro large. apply none;exists i;split;[exact hi|].
   intros k y number. assert(no:~er_order M (rho i)y).
   { intro below;destruct(enfs_below_index M classic HM k y (rho i) number below)as [s [_ value]].
     apply large;now exists s. }
   split;[destruct(ean_order_total M classic HM (rho i)y);tauto|exact no]. }
 destruct(list_of_names M arity rho each)as [xs [len digits]].
 apply bad;apply (no_standard_failure M classic HM rho xs q m b bp wf ltac:(now rewrite len)
   digits ltac:(now rewrite len));unfold Ground.sentence;now rewrite len.
Qed.

Theorem necessary_counterexample (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
 m b (term:Transfer.closed_at(Transfer.classifier phi m b))
 (missing:~Provable TEA(ea_superexp_translation phi)):
 exists M,er_model M /\ (forall margin stage, fails M phi margin stage) /\
 exists n q rho i, phi=hfm_prefix n q /\ bounded q /\ scoped n q=true /\
 epn_values_in M(eas_domain M superexp_cut_template)n rho /\
 ~sum_rel_denote M(eas_domain M superexp_cut_template)rho q /\ i<n /\ above_all M(rho i).
Proof.
 destruct(find_failure classic phi syntax missing)as [M [HM failed]].
 exists M;split;[exact HM|];split;[exact(lift_failure M classic HM phi failed)|].
 destruct failed as (n & q & rho & shape & bp & wf & sc & inside & bad).
 subst phi;destruct(bad_parameter M classic HM n q rho bp wf sc inside bad m b term)as [i [hi inf]].
 exists n,q,rho,i;repeat apply conj;auto.
Qed.
Print Assumptions bad_parameter.
Print Assumptions necessary_counterexample.
