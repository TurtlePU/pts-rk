(** Empty-context R deduction for each original separation sentence in a
    finite list. The stopped branch uses the original accepted Hw lines. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert ProofCode.
From Robinson Require Import FiniteFold.
From UniformLogic Require Branch.
From ClosedCut Require Stopped Finite.
From ModelChoice Require Virtual.
From ModelPacking Require Registers.
From TableHierarchy Require Language.
From RankFragment Require Import Reading Choice World Endpoint.
From RankFragment Require Syntax.
From Algebraic Require Domain Lines Complete.
From ModelQuery Require World.
From SelectedModel Require Certificate.
Import FirstOrder FunctionalSyntax ListNotations.
Definition translated ps p:=Branch.choose(Virtual.stopped Stopped.law)
 (@Finite.assertion 0 (Registers.later(TableHierarchy.Language.sentence p)))(RankFragment.World.continuing ps p).
Lemma stopped cert p (ok:T.check_proof T.THFinite cert p=true):
 derives [] (implication(Virtual.stopped Stopped.law)
 (@Finite.assertion 0 (Registers.later(TableHierarchy.Language.sentence p)))).
Proof. apply Finite.publish;intros n G b xs report.
   rewrite(Registers.formula_at _ n _ (Certificate.table xs)(fun _=>eq_refl)).
   pose(w:=Algebraic.Domain.world G xs).
   pose(pr:=Lines.replay (T.axiom_formula T.THFinite) w cert p
   (fun t q used ax=>Complete.axioms n G b xs report t q ax) ok).
   apply(pr w (World.id w)(Certificate.table xs)80(fun _=>0));[repeat split;reflexivity|lia|].
   intro i;exact(Algebraic.Domain.default G b xs report 0).
Qed.
Theorem combine ps cert p(ok:T.check_proof T.THFinite cert p=true)(l:RankFragment.World.law ps p):
 derives [] (translated ps p).
Proof. apply conjunction_intro;[exact(stopped cert p ok)|apply implication_intro,RankFragment.World.publish;[exact l|]].
 eapply implication_elim;[exact(conjunction_right _ _ _ _ (Virtual.split_exact Stopped.law _))|apply here_rule]. Qed.
Lemma source T' a p(lang:T'=T.TH \/ T'=T.THFinite)(term_ok:T.term_wf T' a=true)(wf:T.formula_wf T' p=true):
 T.axiom_formula T'(T.HSep a p)=Some(T.separation_formula a p).
Proof. assert(g:T.formula_wf T'(T.separation_formula a p)=true).
 { unfold T.separation_formula,H.Ex,H.Iff,H.And,T.mem;cbn [T.formula_wf T.term_wf];
   rewrite !T.formula_wf_ren,!T.term_wf_ren,term_ok,wf;destruct lang as[->| ->];reflexivity. }
 destruct lang as[->| ->];unfold T.axiom_formula;cbn [T.raw_axiom T.is_h T.guard];rewrite g;reflexivity. Qed.
Lemma same_term t:T.term_wf T.THFinite t=T.term_wf T.TH t.
Proof. induction t as[i|i|[|i]t ih|i a b];cbn;auto. Qed.
Lemma same_language p:T.formula_wf T.THFinite p=T.formula_wf T.TH p.
Proof. induction p as[a b|j a|[|j]a b|j a b c|p hp q hq|p hp|p hp];cbn;now rewrite ?same_term,?hp,?hq. Qed.
Theorem separation ps p a k(listed:In p ps)(wf:T.formula_wf T.TH p=true)(term_ok:T.term_wf T.TH a=true):
 derives [] (translated ps (close k(T.separation_formula a p))).
Proof.
 apply(combine ps (lines k a p));[apply checked_gen,Hilbert.check_ax,source;[now right|now rewrite same_term|now rewrite same_language]|].
 apply RankFragment.World.many;intros n G u v cl choice args;rewrite <-(Syntax.term_exact _ term_ok).
 exact(Choice.separate G ps u p (Syntax.object a) v listed cl choice args).
Qed.
Print Assumptions separation.
