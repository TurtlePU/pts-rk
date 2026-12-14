(** Introduce the actual Hw existential, implications and negative conjunctions
    from the usual positive subset column in functional R. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From ModelChoice Require Moves.
From TableHierarchy Require Import Check Language.
From HSepAdapter Require Rename.
Import ListNotations FirstOrder FunctionalSyntax.

Definition meet {n} (p q:formula n) := neg(implication p (neg q)).
Definition iff_pos {n} (p q:formula n) := conjunction (implication p q)(implication q p).
Lemma pack {n} G (p q:formula n) (hp:derives G p) (hq:derives G q) : derives G(meet p q).
Proof.
 apply implication_intro. eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under,hp]|apply under,hq].
Qed.
Lemma project {n} G (p q:formula n) (h:derives G(meet p q)) : derives G(conjunction p q).
Proof.
 apply conjunction_intro;apply classical,implication_intro;
 eapply implication_elim;[apply under,h|apply implication_intro,implication_intro|
                          apply under,h|apply implication_intro,under,here_rule].
 eapply implication_elim;[apply under,under,here_rule|apply under,here_rule].
Qed.
Lemma convert {n} (l a p:formula n) G (col:derives G(iff_pos l(conjunction a p))) :
 derives G(meet (implication l(meet a p))(implication(meet a p)l)).
Proof.
 apply pack;apply implication_intro.
 - pose proof (implication_elim _ _ _ _ (under _ _ _ (conjunction_left _ _ _ _ col))
    (here_rule G l)) as bits.
   apply pack;[eapply conjunction_left|eapply conjunction_right];exact bits.
 - eapply implication_elim;[apply under;exact(conjunction_right _ _ _ _ col)|apply project,here_rule].
Qed.
Lemma fresh_at {n} G (a:formula(S n)) (d:derives G(universal a)) :
 derives (map (frename fsucc) G) a.
Proof.
 pose proof (Moves.proof _ _ d _ fsucc _ (fun b h=>in_map _ _ _ h)) as lift.
 pose proof (universal_elim _ _ (frename (weak fsucc) a) (variable fzero) lift) as at0.
 now rewrite Branch.open_fresh in at0.
Qed.
Lemma all_map {n} G (b p q:formula(S n)) (step:forall J, derives J p->derives J q)
 (d:derives G(universal(implication b p))) : derives G(universal(implication b q)).
Proof.
 apply universal_intro,implication_intro,step.
 eapply implication_elim;[apply under;exact(fresh_at G _ d)|apply here_rule].
Qed.
Lemma exists_map {n} G (b p q:formula(S n)) (step:forall J, derives J p->derives J q)
 (d:derives G(existential(conjunction b p))) : derives G(neg(universal(implication b(neg q)))).
Proof.
 set (all:=universal(implication b (neg q))). apply implication_intro.
 eapply existential_elim;[apply under;exact d|].
 pose proof(fresh_at (all::G) _ (here_rule G all))as use.
 eapply implication_elim;[eapply implication_elim;
 [apply under;exact use|eapply conjunction_left,here_rule]|apply step; eapply conjunction_right,here_rule].
Qed.
Definition column a p f env :=
 let member:=mem(S f)f in let bits:=both(Rename.base a f env)(Rename.test p f env) in
 both(arr member bits)(arr bits member).
Definition subset a p f env := some_ f (every (S f)(column a p f env)).
Theorem from_column {n} G (e:nat->term n) a p f env
 (chosen:derives G (fm e (expand(subset a p f env)))) :
 derives G (fm e (expand(interpret(Theories.separation_formula a p) f env))).
Proof.
 rewrite Rename.literal. unfold Rename.original,subset in *.
 eapply exists_map;[|exact chosen]. intros J h. eapply all_map;[|exact h].
 intros;apply convert;assumption.
Qed.
Print Assumptions from_column.
