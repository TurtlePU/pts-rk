(** The local binder stack consists of actual object-R variables. Moving a
    value from the physical word to that stack preserves every Hw formula. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From UniformLogic Require Branch.
From ModelChoice Require Virtual Moves.
From ModelQuery Require Compiler.
From ClosedCut Require Laws Stabilizer.
From ClosedGen Require Import Physical Lookup Meaning.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation tr := (trename fsucc).
Local Abbreviation fresh := (variable fzero).
Local Abbreviation more G := (map (frename fsucc) G).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Lemma refl {n} G (P:formula n):derives G(iff P P).
Proof. apply conjunction_intro;apply implication_intro,here_rule. Qed.
Lemma meet {n} G (a b c d:formula n):derives G(iff a b)->derives G(iff c d)->
 derives G(iff(conjunction a c)(conjunction b d)).
Proof. intros h j;apply conjunction_intro;apply implication_intro;apply conjunction_intro;
 eapply implication_elim;[apply under;exact(lhs h)|eapply conjunction_left;apply here_rule|
 apply under;exact(lhs j)|eapply conjunction_right;apply here_rule|apply under;exact(rhs h)|eapply conjunction_left;apply here_rule|
 apply under;exact(rhs j)|eapply conjunction_right;apply here_rule]. Qed.
Lemma ex_map {n} G (a b:formula(S n))(q:derives(more G)(implication a b)):
 derives G(implication(existential a)(existential b)).
Proof.
 apply implication_intro;eapply existential_elim;[apply here_rule|].
 apply(existential_intro _ _ _ fresh);rewrite Branch.open_fresh.
 exact(mp(under _ _ _ (under _ _ _ q))(here_rule _ _)).
Qed.
Lemma ex_iff {n} G (a b:formula(S n))(q:derives(more G)(iff a b)):
 derives G(iff(existential a)(existential b)).
Proof. apply conjunction_intro;apply ex_map;[exact(lhs q)|exact(rhs q)]. Qed.
Lemma all_map {n} G (a b:formula(S n))(q:derives(more G)(implication a b)):
 derives G(implication(universal a)(universal b)).
Proof.
 apply implication_intro,universal_intro;eapply implication_elim;[apply under;exact q|].
 rewrite <-Branch.open_fresh;apply universal_elim,here_rule.
Qed.
Lemma all_iff {n} G (a b:formula(S n))(q:derives(more G)(iff a b)):
 derives G(iff(universal a)(universal b)).
Proof. apply conjunction_intro;apply all_map;[exact(lhs q)|exact(rhs q)]. Qed.

Record state L {n} G (x s:term n):Prop:=State {
 closed:derives G(Virtual.closed(Laws.extend L)); hd:derives G(guard L x); tl:derives G(guard L s)
}.
Lemma up L {n} G (x s:term n)(h:state L G x s):state L(more G)(tr x)(tr s).
Proof.
 destruct h as [cl X S'];constructor.
 - exact(Stabilizer.closed_move _ _ _ _ fsucc (fun A a=>in_map _ _ _ a)cl).
 - exact(Stabilizer.move _ _ _ _ _ fsucc (fun A a=>in_map _ _ _ a)X).
 - exact(Stabilizer.move _ _ _ _ _ fsucc (fun A a=>in_map _ _ _ a)S').
Qed.
Lemma var L {n} G (x s:term n) xs i v (h:state L G x s):
 derives G(iff(resolve xs(cons x s)i v)(resolve(xs++[x])s i v)).
Proof.
 revert i;induction xs as [|a rest ih];intros [|i];cbn [List.app resolve];
 [destruct h;apply(Lookup.update L G x s v 0);assumption|destruct h;apply(Lookup.update L G x s v (S i));assumption|apply refl|apply ih].
Qed.
Lemma lift_app {n}(xs:list(term n))x:liftv(xs++[x])=liftv xs++[tr x].
Proof. unfold liftv;now rewrite map_app. Qed.
Lemma term L I t : forall n G bank xs (x s v:term n), state L G x s->
 derives G(iff(value L I bank xs(cons x s)t v)(value L I bank(xs++[x])s t v)).
Proof.
 induction t;intros ar G bank xs x s v h;cbn [value];try apply refl.
 - apply(var L);exact h.
 - destruct n;[|apply refl]. apply ex_iff,meet;[apply refl|]. apply meet;[|apply refl].
   rewrite lift_app;apply IHt,up,h.
Qed.
Lemma atom L I {n} (bank0:nat->FirstOrder.term n) G (xs:list(FirstOrder.term n)) x s u v r (h:state L G x s):
 derives G(iff(Meaning.atom L I bank0 xs(cons x s)u v r)(Meaning.atom L I bank0(xs++[x])s u v r)).
Proof.
 unfold Meaning.atom;apply ex_iff,meet;[apply refl|]. apply meet.
 - rewrite lift_app;apply term,up,h.
 - apply ex_iff,meet;[apply refl|];apply meet;[|apply refl].
   rewrite !lift_app;apply term,up,up,h.
Qed.
Theorem formula L I p : forall n G bank xs (x s:FirstOrder.term n),state L G x s->
 derives G(iff(direct L I bank xs(cons x s)p)(direct L I bank(xs++[x])s p)).
Proof.
 induction p;intros ar G bank xs x s h;cbn [direct];try apply refl.
 - apply atom,h.
 - destruct n;[apply atom,h|apply refl].
 - apply Compiler.imp_map;[apply IHp1|apply IHp2];exact h.
 - apply Compiler.not_map,IHp,h.
 - apply all_iff,Compiler.imp_map;[apply refl|]. rewrite lift_app.
   apply (IHp _ _ _ (fresh::liftv xs) (tr x)(tr s)),up,h.
Qed.
Print Assumptions formula.
