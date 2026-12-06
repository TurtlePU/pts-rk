(** Closed EA consequence for the same three unbounded quantifiers as
    Reading.close. Its bounded matrix is DiagramMatrix.fm, unchanged. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Hw Require Import EAPredicateCut HFiniteMarginSemantics EAInterpretation EACutSumSemantics.
From Pi1Limits Require Export FiniteCostReadMatrix.
From Pi1Reflection Require DiagramMatrix.
From CutTransfer Require Prefix.
From FiniteReflection Require Reading.
Unset Implicit Arguments.

Lemma term_scope n d (v:Fin n->Hw.Syntax.term)(ok:forall i,scoped_term d(v i)=true)t:
 scoped_term d(DiagramMatrix.tm v t)=true.
Proof. induction t;cbn;auto;now rewrite ?IHt,?IHt1,?IHt2. Qed.
Lemma lift_scope n d (v:Fin n->Hw.Syntax.term)(ok:forall i,scoped_term d(v i)=true):
 forall i,scoped_term(S d)(DiagramMatrix.lift v i)=true.
Proof.
 intro i;dependent elimination i;cbn [DiagramMatrix.lift fin_match];[reflexivity|].
 assert(sc:scoped d(Hw.Syntax.Eq(v f)(v f))=true)by(cbn;rewrite ok;reflexivity).
 pose proof(scoped_ren d (S d) S _ ltac:(intros;lia) sc)as moved.
 cbn in moved;now rewrite andb_diag in moved.
Qed.
Lemma bounded_scope n p (yes:@DiagramMatrix.bounded_fo n p):
 forall d v,(forall i,scoped_term d(v i)=true)->scoped d(DiagramMatrix.fm v p)=true.
Proof.
 induction yes;intros d v ok;cbn [DiagramMatrix.fm scoped Hw.Syntax.And Hw.Theories.le].
 all:repeat rewrite ?term_scope by (auto using lift_scope).
 all:rewrite ?IHyes1,?IHyes2,?IHyes by (auto using lift_scope);try reflexivity.
Qed.
Lemma formed g p:formula_wf TEA(denial g p)=true /\ closed(denial g p)=true.
Proof.
 change(formula_wf TEA(DiagramMatrix.fm slots(DiagramMatrix.body g p))=true /\
   scoped 3(DiagramMatrix.fm slots(DiagramMatrix.body g p))=true).
 split.
 - apply DiagramMatrix.wf_bounded;[apply DiagramMatrix.body_bound|].
   unfold slots;repeat apply DiagramMatrix.lifted;intros;reflexivity.
 - apply bounded_scope;[apply DiagramMatrix.body_bound|].
   unfold slots;repeat apply lift_scope;intros;reflexivity.
Qed.

Theorem transport (classic:h_classical) b margin phi (accept:pi1_pred_sentenceb phi=true):
 Provable TEA(Imp(Not(ea_superexp_translation phi))(denial(Prefix.stage b)(full_nat_translation margin phi))).
Proof.
 pose proof accept as tests;unfold pi1_pred_sentenceb in tests;repeat rewrite andb_true_iff in tests.
 destruct tests as [[wf cls] _];apply(@ea_model_semantic_completeness classic).
 - change(formula_wf TEA(ea_superexp_translation phi) && formula_wf TEA(denial(Prefix.stage b)(full_nat_translation margin phi))=true).
   rewrite ea_superexp_translation_language by exact wf;apply formed.
 - change(scoped 0(ea_superexp_translation phi) && closed(denial(Prefix.stage b)(full_nat_translation margin phi))=true).
   rewrite ea_superexp_translation_scoped by exact cls;apply formed.
 - intros M hm rho no;pose(A:=er_model_algebra M hm).
   assert(counter:~sum_rel_denote M(eas_domain M superexp_cut_template)rho phi).
   { intro yes;apply no,(proj2(eas_interpretation_denote M A superexp_cut_template phi
       (superexp_cut_formula_scoped 1(Var 0)eq_refl)wf rho)),yes. }
   destruct(hfm_accepted_decompose phi accept)as(arity & q & pos & eqn & bd & wq & sq).
   rewrite eqn in counter,cls|-*;destruct(eapf_prefix_counterexample M classic _ _ _ _ counter)
     as [parameters [cut bad]].
   destruct(eacm_finite_cut_bound M classic hm arity parameters cut)as [x [inside below]].
   destruct(FiniteCostReadModel.from_tuple classic hm margin arity q bd wq sq cls x inside parameters below bad b)
      as(top & per & data & D & height & cap & base & span & funded & tower & sp & sd & hit & fail).
   exact(reject hm classic top per data _ _ rho hit).
Qed.
Print Assumptions formed.
Print Assumptions transport.
