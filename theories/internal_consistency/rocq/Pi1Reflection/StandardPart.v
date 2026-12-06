(** Absolute truth on the standard part of every EA model, for the actual
    predicate-only matrix, including bounded quantification and operation graphs. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HFiniteMarginSemantics HSetSemantics EARelationalSemantics EARelationalModelLaws
 SumRelationalSemantics EASumSemantics EACutSumSemantics EAPredicateCut
 SuperexponentialCut EAAckermannNumerals EANativeFiniteSemantics.
From Pi1Reflection Require Equations.
From CutTransfer Require Ground Transfer.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Fixpoint flat p := match p with
 | Imp a b=>Imp(flat a)(flat b) | Not a=>Not(flat a) | All a=>All(flat a)
 | a=>ea_superexp_translation a end.
Lemma language p :formula_wf TPred p=true->formula_wf TEA(flat p)=true.
Proof.
 induction p;intro h;try solve[apply ea_superexp_translation_language;exact h].
 - apply andb_true_iff in h;apply andb_true_iff;tauto.
 - now apply IHp.
 - now apply IHp.
Qed.
Lemma scope n p: scoped n p=true->scoped n(flat p)=true.
Proof.
 revert n;induction p;intros slots h;try solve[apply ea_superexp_translation_scoped;exact h].
 - apply andb_true_iff in h as [l r];apply andb_true_iff;split;auto.
 - now apply IHp.
 - now apply IHp.
Qed.
Lemma bounded_flat p : bounded p->bounded(flat p).
Proof.
 intro h;induction h as [a b|r a|r a b|r a b c|p bp ih|p q bp ih bq jh|t p fresh bp ih].
 - constructor.
 - constructor.
 - destruct r as [|[|r]];constructor.
 - destruct r;constructor.
 - constructor;assumption.
 - constructor;assumption.
 - change(bounded(All(Imp(le(Var 0)t)(flat p))));constructor;assumption.
Qed.
Lemma standard p nu : formula_denote nu(flat p)<->predicate_arithmetic_denote nu p.
Proof.
 revert nu;induction p;intro nu;try solve[apply ea_superexp_translation_standard].
 - cbn [flat formula_denote predicate_arithmetic_denote];now rewrite IHp1,IHp2.
 - cbn [flat formula_denote predicate_arithmetic_denote];now rewrite IHp.
 - cbn [flat formula_denote predicate_arithmetic_denote];split;intros h x;apply IHp,h.
Qed.
Lemma model M (A:er_algebra M) p (wf:formula_wf TPred p=true):forall rho,
 er_formula_denote M rho(flat p)<->sum_rel_denote M(fun _=>True)rho p.
Proof.
 induction p;intro rho;try solve[apply (eas_interpretation_denote M A superexp_cut_template _
     (superexp_cut_formula_scoped 1 (Var 0) eq_refl) wf rho)].
 - apply andb_true_iff in wf as [l r]. cbn [flat sum_rel_denote er_formula_denote];now rewrite IHp1,IHp2.
 - cbn [flat sum_rel_denote er_formula_denote];now rewrite IHp.
 - cbn [flat sum_rel_denote er_formula_denote];split;[intros all x _;now apply IHp|intros all x;apply IHp;auto].
Qed.

Definition names M (rho:er_valuation M) (xs:list nat) :=
 forall i,i<length xs->eaa_index_value M (nth i xs 0)(rho i).

Theorem agreement M (classic:h_classical) (HM:er_model M) rho xs p
 (bp:bounded p)(wf:formula_wf TPred p=true)(sc:scoped(length xs)p=true)(local:names M rho xs)
 (incut:epn_values_in M(eas_domain M superexp_cut_template)(length xs)rho):
 sum_rel_denote M(eas_domain M superexp_cut_template)rho p <->
 predicate_arithmetic_denote(Ground.assignment xs)p.
Proof.
 rewrite (epn_bounded_absolute M _ p
   ltac:(intros x y h xy;exact(eas_superexp_downward M classic HM x y xy h))
   bp wf (length xs) rho sc incut).
 pose(A:=er_model_algebra M HM);rewrite <-(model M A p wf rho),<-(standard p (Ground.assignment xs)).
 destruct(er_zero_total M A)as [z hz].
 pose(sigma:=fun i=>if i<?length xs then Var i else zero).
 pose(tau:=fun i=>if i<?length xs then rho i else z).
 assert(same:subst sigma(flat p)=flat p).
 { rewrite <-(subst_id (flat p)) at 2;apply(subst_ext_scoped (length xs));[|apply scope,sc].
   intros i hi;unfold sigma;rewrite (proj2(Nat.ltb_lt _ _) hi);reflexivity. }
 rewrite <-same at 1.
 rewrite (er_formula_denote_subst M A rho tau sigma (flat p) ltac:(intro i;unfold tau,sigma;destruct(i<?length xs);[apply er_var_eval;exact A|exact hz])).
 apply (enfs_bounded_denote M classic HM _ (bounded_flat p bp) _ _);[|apply language,wf].
 intro i;unfold tau,Ground.assignment;rewrite Nat2N.id;destruct(i<?length xs)eqn:in_range.
 - apply local;now apply Nat.ltb_lt.
 - apply Nat.ltb_ge in in_range;rewrite nth_overflow by assumption;exact hz.
Qed.

Theorem no_standard_failure M (classic:h_classical)(HM:er_model M) rho xs p m b
 (bp:bounded p)(wf:formula_wf TPred p=true)(sc:scoped(length xs)p=true)(local:names M rho xs)
 (incut:epn_values_in M(eas_domain M superexp_cut_template)(length xs)rho)
 (term:Transfer.closed_at(Transfer.classifier(Ground.sentence xs p)m b)):
 sum_rel_denote M(eas_domain M superexp_cut_template)rho p.
Proof.
 apply (proj2(agreement M classic HM rho xs p bp wf sc local incut)).
 apply Equations.equation;[exact bp|exact(Equations.from_inhabitant classic m b xs p bp wf sc term)].
Qed.
Print Assumptions agreement.
Print Assumptions no_standard_failure.
