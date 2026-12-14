(** Pad a common upper bound for the proof and its verifier witnesses.
    Thus all free inputs of the checker belong to the same initial segment.
    The separate predicate-translation evaluation cap is handled by Hw. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics ArithmeticGraphs TraceFormulas
 SuperexponentialCut EARelationalSemantics EARelationalModelLaws EANativeOrder EASumSemantics
 EAModelCompleteness EAPredicateNormalization EAPredicateCut SumRelationalSemantics.
From Pi1Reification Require Cuts.
From Pi1Reflection Require StandardPart.
From Pi1Limits Require ShortcutDenial.
Unset Implicit Arguments.

Fixpoint bounds n :=
 match n with
 | 0 => Eq (Var 0) (Var 0)
 | S j => And (le (Var (S j)) (Var 0)) (bounds j)
 end.
Definition witness n bad := And (ren S bad) (bounds n).
Definition sentence n bad := ShortcutDenial.sentence n (witness n bad).

Lemma bound_syntax n : formula_wf TEA (bounds n)=true /\ bounded (bounds n) /\
 forall m, n<m -> scoped m (bounds n)=true.
Proof.
 induction n as [|n [wf [bd sc]]].
 - repeat split;[constructor|]. intros m hm;destruct m;[lia|reflexivity].
 - split;[cbn;now rewrite wf|]. split.
   + apply arithmetic_bounded_and;[constructor|exact bd].
   + intros m hm. unfold And;cbn [bounds scoped le scoped_term].
     assert (i:(S n <? m)=true) by (apply Nat.ltb_lt;lia).
     assert (z:(0 <? m)=true) by (apply Nat.ltb_lt;lia).
     change ((((S n <? m) && (0 <? m)) && scoped m (bounds n))=true).
     now rewrite i,z,(sc m ltac:(lia)).
Qed.

Lemma syntax n bad (bd:delta0b TEA bad=true) (sc:scoped n bad=true) :
 delta0b TEA (witness n bad)=true /\ scoped (S n) (witness n bad)=true.
Proof.
 destruct(bound_syntax n) as [wf [small fit]].
 destruct(proj1(delta0b_correct TEA _) bd) as [wb bb].
 assert(sr:scoped (S n)(ren S bad)=true) by (apply(scoped_ren n);[intros;lia|exact sc]).
 split.
 - apply delta0b_correct;split.
   + unfold witness,And;cbn [formula_wf];now rewrite formula_wf_ren,wb,wf.
   + apply arithmetic_bounded_and;[now apply bounded_ren|exact small].
 - unfold witness,And;cbn [scoped];now rewrite sr,(fit (S n) ltac:(lia)).
Qed.

Section Tuples.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma read_bounds n b rho : er_formula_denote M (er_extend M b rho) (bounds n) <->
 forall i,i<n -> er_order M (rho i) b.
Proof.
 induction n as [|n IH].
 - split;[intros _ i hi;lia|intros _].
   exact(proj2(er_eq_values M A _ _ _ b b (er_var_eval M A _ 0)(er_var_eval M A _ 0))(er_eq_refl M A b)).
 - cbn [bounds];rewrite(er_and_denote M classic),IH,
      (er_le_values M A _ _ _ (rho n) b (er_var_eval M A _ (S n))(er_var_eval M A _ 0)).
   split.
   + intros [last rest] i hi. destruct(Nat.eq_dec i n) as [->|ne];[exact last|apply rest;lia].
   + intros fit;split;[apply fit;lia|intros;apply fit;lia].
Qed.

Lemma read n bad b rho : er_formula_denote M (er_extend M b rho) (witness n bad) <->
 er_formula_denote M rho bad /\ forall i,i<n -> er_order M (rho i) b.
Proof. unfold witness;rewrite (er_and_denote M classic),(read_bounds n),(er_formula_denote_ren M A).
 reflexivity. Qed.

Lemma upper n rho : exists b, forall i,i<n -> er_order M (rho i) b.
Proof.
 induction n as [|n [b small]];[exists(er_default M);intros;lia|].
 destruct(ean_order_total M classic hm (rho n) b) as [leq|leq].
 - exists b;intros i hi;destruct(Nat.eq_dec i n) as [->|ne];[exact leq|apply small;lia].
 - exists(rho n);intros i hi;destruct(Nat.eq_dec i n) as [->|ne].
   + apply ean_order_reflexive;assumption.
   + exact(ean_order_transitive M classic hm (rho i) b (rho n) (small i ltac:(lia)) leq).
Qed.

Lemma plain k n bad rho :
 er_formula_denote M rho (epn_all k (All(Not(witness n bad)))) <->
 er_formula_denote M rho (epn_all k (Not bad)).
Proof.
 revert rho;induction k;intro rho.
 - split.
   + intros none yes. destruct(upper n rho) as [b bound].
     apply(none b),(proj2(read n bad b rho));auto.
   + intros none b seen;exact(none(proj1(proj1(read n bad b rho) seen))).
 - split;intros all x;[apply(proj1(IHk _))|apply(proj2(IHk _))];apply all.
Qed.
End Tuples.

Section Translation.
Context (classic:h_classical) (n:nat) (bad:formula)
 (bd:delta0b TEA bad=true) (sc:scoped n bad=true).
Let formed:=syntax n bad bd sc.

Theorem ordinary :
 Provable TEA (Iff (StandardPart.flat(sentence n bad)) (epn_all n (Not bad))).
Proof.
 destruct formed as [wp sp].
 pose proof(ShortcutDenial.ordinary classic n (witness n bad) wp sp) as eqv.
 assert (well:formula_wf TEA (epn_all n (Not bad))=true).
 { assert (preserve:forall k f,formula_wf TEA f=true -> formula_wf TEA(epn_all k f)=true).
   { induction k;intros;[assumption|apply IHk;assumption]. }
   apply preserve;exact(proj1(proj1(delta0b_correct TEA _) bd)). }
 assert (scope:forall k i f, scoped (k+i) f=true -> scoped i (epn_all k f)=true).
 { induction k;intros i f fit;[exact fit|]. apply IHk;replace (k+S i) with (S k+i) by lia;exact fit. }
 pose proof(ShortcutDenial.accepted n (witness n bad) wp sp) as acc.
 change (pi1_pred_sentenceb (sentence n bad)=true) in acc.
 unfold pi1_pred_sentenceb in acc;repeat rewrite andb_true_iff in acc.
 assert (wf:formula_wf TPred (sentence n bad)=true) by tauto.
 assert (cl:closed(sentence n bad)=true) by tauto.
 assert (cc:scoped 0 (epn_all n (Not bad))=true) by (apply scope;rewrite Nat.add_0_r;exact sc).
 apply (@ea_model_semantic_completeness classic).
 - unfold Iff,And;cbn [formula_wf];rewrite (StandardPart.language _ wf),well;reflexivity.
 - unfold closed,Iff,And;cbn [scoped];rewrite (StandardPart.scope 0 _ cl),cc;reflexivity.
 - intros M hm rho;apply(proj2(er_iff_denote M classic _ _ _)).
   pose proof(proj1(er_iff_denote M classic _ _ _)(er_provable_sound M classic hm _ eqv rho)) as eqp.
   assert (last:forall k f,epn_all (S k) f=epn_all k (All f)).
   { induction k;intro f;[reflexivity|exact(f_equal All (IHk f))]. }
   unfold ShortcutDenial.denial in eqp;rewrite last in eqp.
   exact(iff_trans eqp (plain M classic hm n n bad rho)).
Qed.

(** The subcut can depend on the padded majorant. A local exclusion with
    all verifier registers in that subcut suffices for both Hw guards. *)
Theorem guarded (local:forall M,er_model M -> forall b a,
 er_exponent M b a -> eas_domain M superexp_cut_template a ->
 exists J,epn_initial_segment M J /\ J b /\
  forall rho,epn_values_in M J n rho -> ~er_formula_denote M rho bad)
 two : Provable TEA (Cuts.on_cut two (sentence n bad)).
Proof.
 destruct formed as [wp sp]. apply(ShortcutDenial.guarded classic n (witness n bad) wp sp);unfold ShortcutDenial.local_exclusion.
 intros M hm rho b a first height seen.
 destruct(local M hm b a first height) as (J & initial & member & exclude).
 destruct(proj1(read M classic hm n bad b rho) seen) as [counter upper_bound].
 apply(exclude rho);[intros i hi;exact(initial (rho i) b (upper_bound i hi) member)|exact counter].
Qed.
End Translation.

(** For a bounded predicate-language verifier, the local hypothesis now
    speaks solely about its interpretation *in* the proposed subcut. *)
Theorem from_subcut (classic:h_classical) n checker
 (wf:formula_wf TPred checker=true) (small:bounded checker) (sc:scoped n checker=true)
 (local:forall M,er_model M -> forall b a,
    er_exponent M b a -> eas_domain M superexp_cut_template a ->
    exists J,epn_initial_segment M J /\ J b /\
      forall rho,epn_values_in M J n rho -> ~sum_rel_denote M J rho checker) :
 let raw:=StandardPart.flat checker in
 let phi:=sentence n raw in
 pi1_pred_sentenceb phi=true /\
 Provable TEA (Iff (StandardPart.flat phi) (epn_all n (Not raw))) /\
 forall two,Provable TEA (Cuts.on_cut two phi).
Proof.
 intros raw phi.
 assert(bd:delta0b TEA raw=true).
 { apply delta0b_correct;split;[apply StandardPart.language,wf|apply StandardPart.bounded_flat,small]. }
 pose proof(StandardPart.scope n checker sc) as scope.
 destruct(syntax n raw bd scope) as [wb ws].
 split;[apply(ShortcutDenial.accepted n _ wb ws)|].
 split;[exact(ordinary classic n raw bd scope)|].
 intro two;apply(guarded classic n raw bd scope).
 intros M hm b a power height.
 destruct(local M hm b a power height) as (J & initial & member & safe).
 exists J;split;[exact initial|]. split;[exact member|].
 intros rho fit seen;apply(safe rho fit).
 apply(proj2(epn_bounded_absolute M J checker initial small wf n rho sc fit)).
 exact(proj1(StandardPart.model M (er_model_algebra M hm) checker wf rho) seen).
Qed.

Print Assumptions from_subcut.
Print Assumptions ordinary.
Print Assumptions guarded.
