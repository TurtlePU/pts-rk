(** Slot zero is the proof code. Arbitrarily many additional universal
    verifier registers follow it in the unpadded denial. The padded matrix
    inserts the two exponential outputs between the proof and those registers. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics ArithmeticGraphs RelationalInterpretation
 SuperexponentialCut EAInterpretation EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
 EANativeCodingSyntax SumRelationalSemantics EASumSemantics EACutSumSemantics EAPredicateNormalization
 EAPredicateCut EAPredicateBoundedDeltaSyntax EAPredicateBoundedDeltaSemantics
 EAModelCompleteness EADoubleCutDownward.
From Hw Require Import TraceFormulas.
From Pi1Reflection Require StandardPart.
From Pi1Reification Require Cuts.
From Pi1Limits Require DoubleExponent.
Unset Implicit Arguments.

Definition proof_slots i := match i with 0 => 0 | S j => S (S (S j)) end.
Definition matrix bad := And (ren proof_slots bad)
  (And (Eq (Var 1) (exp2 (Var 0))) (Eq (Var 2) (exp2 (Var 1)))).
Definition sentence extras bad := epb_delta_negative (S (S (S extras))) (matrix bad).
Definition denial extras bad := epn_all (S extras) (Not bad).

Lemma syntax n bad (bd:delta0b TEA bad=true) (sc:scoped (S n) bad=true) :
 delta0b TEA (matrix bad)=true /\ scoped (S(S(S n))) (matrix bad)=true.
Proof.
 destruct(proj1(delta0b_correct TEA _) bd) as [wf body].
 assert (sr:scoped (S(S(S n))) (ren proof_slots bad)=true).
 { apply(scoped_ren (S n));[intros [|i] fit;cbn;lia|exact sc]. }
 split.
 - apply delta0b_correct;split.
   + unfold matrix,And;cbn [formula_wf];now rewrite formula_wf_ren,wf.
   + apply arithmetic_bounded_and;[now apply bounded_ren|].
     apply arithmetic_bounded_and;constructor.
 - unfold matrix,And;cbn [scoped];now rewrite sr.
Qed.

Lemma decode M (classic:h_classical) (hm:er_model M) rho p a q bad :
 let tau:=er_extend M p (er_extend M a (er_extend M q rho)) in
 er_formula_denote M tau (matrix bad) <->
 er_formula_denote M (er_extend M p rho) bad /\ er_exponent M p a /\ er_exponent M a q.
Proof.
 intros tau;pose(A:=er_model_algebra M hm).
 unfold matrix;rewrite !er_and_denote by exact classic.
 rewrite(er_formula_denote_ren M A).
 assert(read:er_formula_denote M (fun i=>tau(proof_slots i)) bad <->
             er_formula_denote M (er_extend M p rho) bad).
 { apply er_formula_valuation_proper;[exact A|]. intros [|i];apply er_eq_refl,A. }
 rewrite read,(enc_eq_value M A tau (Var 1) _ a (er_var_eval M A tau 1)),
   (enc_eq_value M A tau (Var 2) _ q (er_var_eval M A tau 2)),
   (erv_unary_variable M A tau 1 0 a),(erv_unary_variable M A tau 1 1 q).
 reflexivity.
Qed.

Lemma plain M (classic:h_classical) (hm:er_model M) n bad rho :
 er_formula_denote M rho (epn_all (S(S(S n))) (Not(matrix bad))) <->
 er_formula_denote M rho (denial n bad).
Proof.
 revert rho;induction n as [|n IH];intro rho.
 - change ((forall q a p,~er_formula_denote M (er_extend M p (er_extend M a (er_extend M q rho))) (matrix bad)) <->
      forall p,~er_formula_denote M (er_extend M p rho) bad).
   split.
   + intros none p seen.
     destruct(er_unary_total M (er_model_algebra M hm) 1 p) as [a first].
     destruct(er_unary_total M (er_model_algebra M hm) 1 a) as [q second].
     apply(none q a p),(proj2(decode M classic hm rho p a q bad));auto.
   + intros none q a p seen;apply(none p).
     exact(proj1(proj1(decode M classic hm rho p a q bad) seen)).
 - change ((forall x,er_formula_denote M (er_extend M x rho) (epn_all (S(S(S n))) (Not(matrix bad)))) <->
     forall x,er_formula_denote M (er_extend M x rho) (denial n bad)).
   split;intros all x;[apply(proj1(IH _))|apply(proj2(IH _))];apply all.
Qed.

(** Introduce the remaining relativized universals while retaining the
    membership proofs for previously introduced registers. *)
Local Lemma all_in M D n k rho body
 (previous:epn_values_in M D k rho)
 (finish:forall tau,epn_values_in M D (n+k) tau -> sum_rel_denote M D tau body):
 sum_rel_denote M D rho (epn_all n body).
Proof.
 revert k rho previous finish;induction n as [|n IH];intros k rho previous finish.
 - exact(finish rho previous).
 - intros x inside. apply(IH (S k)).
   + intros [|i] hi;[exact inside|apply previous;lia].
   + intros tau fit;apply finish. replace (S n+k) with (n+S k) by lia;exact fit.
Qed.

Local Lemma all_last k f : epn_all (S k) f = epn_all k (All f).
Proof. induction k;[reflexivity|exact(f_equal All IHk)]. Qed.

Section Translation.
Context (classic:h_classical) (n:nat) (bad:formula)
 (bd:delta0b TEA bad=true) (sc:scoped (S n) bad=true).
Let formed:=syntax n bad bd sc.

Theorem accepted : pi1_pred_sentenceb (sentence n bad)=true.
Proof.
 destruct formed as [b s]. apply epb_delta_negative_guard;
 [exact(proj2(proj1(delta0b_correct TEA _) b))|exact s].
Qed.

Local Lemma language : formula_wf TPred(sentence n bad)=true /\ closed(sentence n bad)=true.
Proof. pose proof accepted as ok. unfold pi1_pred_sentenceb in ok.
 repeat rewrite andb_true_iff in ok;tauto. Qed.

Local Lemma denial_wf : formula_wf TEA (denial n bad)=true.
Proof.
 assert (prefix:forall k f, formula_wf TEA f=true -> formula_wf TEA (epn_all k f)=true).
 { induction k;intros;[assumption|apply IHk;assumption]. }
 unfold denial;apply prefix. exact(proj1(proj1(delta0b_correct TEA _) bd)).
Qed.

Local Lemma denial_scope : closed (denial n bad)=true.
Proof.
 unfold denial,closed.
 assert (scope:forall k i f, scoped (k+i) f=true -> scoped i (epn_all k f)=true).
 { induction k;intros i f fit;[exact fit|]. cbn [epn_all scoped].
   apply IHk;replace (k+S i) with (S k+i) by lia;exact fit. }
 apply scope;rewrite Nat.add_0_r;exact sc.
Qed.

Theorem ordinary : Provable TEA (Iff (StandardPart.flat(sentence n bad)) (denial n bad)).
Proof.
 destruct language as [wf cls]. destruct formed as [wp sp].
 apply (@ea_model_semantic_completeness classic).
 - unfold Iff,And;cbn [formula_wf];rewrite (StandardPart.language _ wf),denial_wf;reflexivity.
 - pose proof denial_scope as ds;unfold closed in ds |- *.
   unfold Iff,And;cbn [scoped];rewrite (StandardPart.scope 0 _ cls),ds;reflexivity.
 - intros M hm rho;apply(proj2(er_iff_denote M classic _ _ _)).
   rewrite(StandardPart.model M (er_model_algebra M hm) _ wf rho).
   unfold sentence;rewrite(epb_delta_negative_denote M classic hm _ _ _ wp sp).
   apply plain;assumption.
Qed.

(** This is the proof-checker-specific input. Its arithmetic hypothesis
    concerns the *first* ordinary power, in the unrelativized EA model. *)
Definition local_exclusion := forall M,er_model M -> forall rho p a,
 er_exponent M p a -> eas_domain M superexp_cut_template a ->
 ~er_formula_denote M (er_extend M p rho) bad.

Theorem guarded (exclude:local_exclusion) two :
 Provable TEA (Cuts.on_cut two (sentence n bad)).
Proof.
 destruct language as [wf cls]. destruct formed as [wp sp].
 assert(ds:scoped 1(Cuts.domain two)=true) by (destruct two;reflexivity).
 replace (Cuts.on_cut two (sentence n bad)) with
   (translate(ea_arithmetic_interpretation(Cuts.domain two))(sentence n bad)) by (destruct two;reflexivity).
 apply (@ea_model_semantic_completeness classic).
 - apply ea_arithmetic_translate_language;[destruct two;reflexivity|exact wf].
 - apply translate_closed;[now apply ea_arithmetic_interpretation_scoped|exact cls].
 - intros M hm rho. pose(A:=er_model_algebra M hm).
   apply(proj2(eas_interpretation_denote M A _ _ ds wf rho)).
   set(D:=eas_domain M (Cuts.domain two)).
   assert(down:epn_initial_segment M D).
   { destruct two;[apply (ecd_initial_segment M classic hm)|].
     intros x y leq hy;exact(eas_superexp_downward M classic hm x y hy leq). }
   change (sum_rel_denote M D rho (epn_all (S(S(S(S n))))
     (Not(epb_delta_matrix (S(S(S n))) (matrix bad) S 0)))).
   rewrite (all_last (S(S(S n)))).
   apply(all_in M D _ 0);[intros i hi;lia|].
   intros tau fits cap in_cap witness.
   assert(seen:er_formula_denote M tau (matrix bad)).
   { apply(epb_delta_existential_cut_sound M classic hm D _ _ tau down wp sp).
     - intros i hi;apply fits;lia.
     - apply(proj2(epn_ex_denote M classic D tau _));exists cap;auto. }
   set(tail:=fun i=>tau (S(S(S i)))).
   assert(eqenv:forall i, er_equality M (tau i)
      (er_extend M (tau 0) (er_extend M (tau 1) (er_extend M (tau 2) tail)) i)).
   { intros [|[|[|i]]];apply er_eq_refl,A. }
   apply(proj1(er_formula_valuation_proper M A _ _ _ eqenv)) in seen.
   destruct(proj1(decode M classic hm tail (tau 0) (tau 1) (tau 2) bad) seen) as [check [first second]].
   apply(exclude M hm tail (tau 0) (tau 1) first);[|exact check].
   apply(DoubleExponent.middle M classic hm two (tau 0) (tau 1) (tau 2) first second).
   apply fits;lia.
Qed.
End Translation.

Print Assumptions accepted.
Print Assumptions ordinary.
Print Assumptions guarded.
