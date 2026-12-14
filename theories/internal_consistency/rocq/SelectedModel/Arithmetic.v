(** On the successor-closed side the search conditions restrict every graph
    argument. Downward closure retains the predecessor required by G3. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Selector.
From UniformTarget Require Cut Partial.
From ModelChoice Require Virtual.
Import ListNotations FirstOrder FunctionalSyntax.
Section Domain.
Variable L : Virtual.condition.
Local Abbreviation admitted := (Virtual.good L).
Local Abbreviation cl := (Virtual.closed L).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).
Local Abbreviation v2 := (variable (fsucc (fsucc fzero))).
Local Abbreviation v3 := (variable (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation left_of h := (conjunction_left _ _ _ _ h).
Local Abbreviation right_of h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).
Local Abbreviation orig h := (Virtual.old_good L _ _ h).
Definition predecessor {n} (x:term n) := existential (conjunction (admitted v0)
 (equal (successor v0) (trename fsucc x))).
Lemma predecessor_ren {n m} (r:Fin n->Fin m) x :
 frename r (predecessor x)=predecessor (trename r x).
Proof. unfold predecessor;cbn [frename];now rewrite Virtual.good_ren,Cut.lift_rename. Qed.
Lemma put_predecessor {n} G (x z:term n) : derives G(admitted z) ->
 derives G(equal (successor z)x) -> derives G(predecessor x).
Proof. intros a b;apply (existential_intro _ _ _ z); unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite Virtual.good_sub,instance_shift_term;now apply conjunction_intro. Qed.
Lemma pred {n} G (x:term n) : derives G (implication(admitted x)(disjunction(equal x zero)(predecessor x))).
Proof.
 apply implication_intro. pose (D:=admitted x::G). pose proof(here_rule G(admitted x))as gx.
 pose proof(left_of(right_of(Cut.local_good D x (orig gx)))) as h.
 pose proof(left_of(mp(all_read D (valuation x) 12 (Arr (Le(V 12)(V 0)) Cut.arithmetic_content) x h)
 (Cut.reflexive D x (orig gx)))) as split.
 eapply disjunction_elim;[exact split|apply disjunction_left,here_rule|apply disjunction_right].
 eapply existential_elim;[apply here_rule|]. rewrite predecessor_ren.
 apply (put_predecessor _ _ v0);[apply (Virtual.down L _ (trename fsucc x))|eapply conjunction_right;apply here_rule].
 - rewrite <-Virtual.good_ren;apply hypothesis;right;right;left;reflexivity.
 - eapply conjunction_left;apply here_rule.
Qed.
Lemma advance {n} G (x:term n) (closed:derives G cl) (a:derives G(admitted x)) :
 derives G(admitted(successor x)).
Proof.
 pose proof(universal_elim _ _ _ x closed) as law. unfold instantiate in law;
 cbn [fsubst tsubst fin_match] in law;rewrite !Virtual.good_sub in law;exact(mp law a).
Qed.
Definition graph {n} (op:term n->term n->term n)(x y z:term n) :=
 conjunction(admitted x)(conjunction(admitted y)(conjunction(admitted z)(equal(op x y)z))).
Lemma put {n} G op (x y z:term n): derives G(admitted x)->derives G(admitted y)->derives G(admitted z)->
 derives G(equal(op x y)z)->derives G(graph op x y z).
Proof. intros;apply conjunction_intro;[assumption|];apply conjunction_intro;[assumption|];now apply conjunction_intro. Qed.
Local Abbreviation value h := (right_of(right_of(right_of h))).
Local Abbreviation ay h := (left_of(right_of h)).
Local Abbreviation az h := (left_of(right_of(right_of h))).
Local Abbreviation laws x y a b := (Cut.pair_laws _ x y (orig a) (orig b)).
Lemma next_add {n} G (x y z:term n)(closed:derives G cl)(h:derives G(graph addition x y z)) :
 derives G(graph addition x (successor y)(successor z)).
Proof.
 apply put;[exact(left_of h)|apply (advance _ _ closed (ay h))|apply (advance _ _ closed (az h))|].
 eapply Partial.chain;[exact(left_of(right_of(right_of(right_of(laws x y (left_of h)(ay h))))))|
 apply Partial.succ_eq;exact(value h)].
Qed.
Lemma next_mul {n} G (x y z w:term n)(closed:derives G cl)(h:derives G(graph multiplication x y z))
 (a:derives G(graph addition z x w)) : derives G(graph multiplication x (successor y) w).
Proof.
 apply put;[exact(left_of h)|apply (advance _ _ closed (ay h))|exact(az a)|].
 eapply Partial.chain;[exact(right_of(right_of(right_of(right_of(right_of(laws x y (left_of h)(ay h)))))))|].
 eapply Partial.chain;[apply Partial.add_eq;exact(value h)|exact(value a)].
Qed.
Definition all_in {n} (body:formula(S n)) := universal(implication(admitted v0)body).
Definition functional (op:term 4->term 4->term 4) : formula 0 :=
 all_in(all_in(all_in(all_in(implication(conjunction(graph op v3 v2 v1)(graph op v3 v2 v0))(equal v1 v0))))).
Definition axioms : list(formula 0) := [
 all_in(all_in(implication(equal(successor v1)(successor v0))(equal v1 v0)));
 all_in(neg(equal zero(successor v0)));
 all_in(disjunction(equal v0 zero)(predecessor v0));
 functional addition;
 all_in(graph addition v0 zero v0);
 all_in(all_in(all_in(implication(graph addition v2 v1 v0)(graph addition v2(successor v1)(successor v0)))));
 functional multiplication;
 all_in(graph multiplication v0 zero zero);
 all_in(all_in(all_in(all_in(implication(conjunction(graph multiplication v3 v2 v1)(graph addition v1 v3 v0))
                                  (graph multiplication v3(successor v2)v0))))) ].
Local Opaque Virtual.good Virtual.closed graph.
Local Ltac open_domains := repeat (apply universal_intro,implication_intro;cbn [map];
 rewrite ?Virtual.closed_ren,?Virtual.good_ren;cbn [trename]).
Local Ltac slot k := lazymatch k with O=>left;reflexivity|S ?j=>right;slot j end.
Local Ltac at_slot k := apply hypothesis;slot k.
Lemma functionality op : derives [cl] (functional op).
Proof. unfold functional;open_domains;apply implication_intro.
 match goal with |-derives (?A :: ?G) _ => pose proof(here_rule G A) as h end.
 eapply Partial.chain;[apply eq_sym_rule;exact(value(left_of h))|exact(value(right_of h))].
Qed.
Theorem interpreted (ordinary:Virtual.standard L) a : In a axioms -> derives [] (implication cl a).
Proof.
 cbn [axioms In]. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|bad]]]]]]]]];try contradiction;
 apply implication_intro;try apply functionality;open_domains.
 - apply Partial.injective;apply (Virtual.old_good L);[at_slot 1|at_slot 0].
 - apply implication_intro;eapply implication_elim;[apply Partial.nonzero,(Virtual.old_good L);at_slot 1|apply eq_sym_rule,here_rule].
 - exact (mp(pred _ v0)(here_rule _ _)).
 - apply put;[apply here_rule|apply (Virtual.all_standard L ordinary _ _ 0)|apply here_rule|].
   exact(value(Partial.add_zero _ v0 (orig(here_rule _ _)))).
 - apply implication_intro,next_add;[at_slot 4|apply here_rule].
 - apply put;[apply here_rule|apply(Virtual.all_standard L ordinary _ _ 0)|apply(Virtual.all_standard L ordinary _ _ 0)|].
   exact(value(Partial.mul_zero _ v0 (orig(here_rule _ _)))).
 - apply implication_intro;eapply (next_mul _ v3 v2 v1 v0);[at_slot 5|eapply conjunction_left;apply here_rule|eapply conjunction_right;apply here_rule].
Qed.
End Domain.
Print Assumptions interpreted.
