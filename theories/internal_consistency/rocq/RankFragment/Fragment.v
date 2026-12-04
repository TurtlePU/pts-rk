(** Any finite family of membership-bounded predicates has its original
    separation axioms on one interpretation, at arbitrary free assignments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From RankPrefix Require Bank Policy Family Bounded.
From RankFragment Require Import Reading Reference Assignment Filter Binder Separation.
Import FirstOrder FunctionalSyntax ListNotations.
Definition pattern t:=let p:=Bounded.formula_of t in code p(width p+width p).
Definition policies ts:=map pattern ts.
Definition menu ts:=Family.menu(policies ts).
Lemma word_agrees {n} G menu t(v:nat->name n)(cl:derives G(Virtual.closed Stopped.law))(args:valid G menu v):
 semantic menu G (Physical.pack(fields(width(Bounded.formula_of t))v))(pattern t)v(Bounded.formula_of t).
Proof.
 intros m J f inc x nm;set(p:=Bounded.formula_of t);fold p.
 pose(u:=move f v);pose(cl':=Stabilizer.closed_move _ _ _ _ _ inc cl).
 assert(args':valid J menu u)by(intro i;exact(Binder.same_name _ _ _ _ inc _ (args i))).
 rewrite Physical.pack_ren,Assignment.moved;fold u.
 unfold pattern;fold p;rewrite <-(Assignment.size(width p)u).
 rewrite <-(Assignment.relevant menu p x u).
 apply conjunction_intro;apply implication_intro.
 - eapply Filter.from_bit;[apply under;exact cl'|apply under;exact nm|apply (Assignment.paid _ menu);apply Reference.weaken,args'|
   apply Assignment.args;[apply Reference.weaken,args'|apply under;exact cl']|apply here_rule].
 - eapply Filter.to_bit;[apply under;exact cl'|apply under;exact nm|apply (Assignment.paid _ menu);apply Reference.weaken,args'|
   apply Assignment.args;[apply Reference.weaken,args'|apply under;exact cl']|apply here_rule].
Qed.
Theorem on_menu {n} G ps t a(v:nat->name n)(listed:In(pattern t)ps)
 (cl:derives G(Virtual.closed Stopped.law))(args:valid G(Family.menu ps)v):
 derives G(at_name(Family.menu ps)v(Theories.separation_formula(Bounded.term_of a)(Bounded.formula_of t))).
Proof. apply(Separation.axiom_at G ps (pattern t) _ _ v _ listed (Reference.term_valid _ _ v a args)
 (word_agrees _ _ t v cl args)). Qed.
Theorem separation {n} G ts t a(v:nat->name n)(listed:In t ts)
 (cl:derives G(Virtual.closed Stopped.law))(args:valid G(menu ts)v):
 derives G(at_name(menu ts)v(Theories.separation_formula(Bounded.term_of a)(Bounded.formula_of t))).
Proof. apply on_menu;[now apply in_map|exact cl|exact args]. Qed.
Print Assumptions separation.
