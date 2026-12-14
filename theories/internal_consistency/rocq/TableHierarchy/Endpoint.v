(** The two Hw quantifiers range over exactly the scalar names at most top. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From TableHierarchy Require Import Check Sequent Language Rules Forward Backward.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma assembled : seq (map expand clauses) (sentence claim).
Proof.
 rewrite literal. change (says (map expand clauses) (every 80 (every 81 open_law))).
 apply intro_all;[reflexivity|]. apply intro_all;[reflexivity|].
 apply hpair;[exact forward|exact backward].
Qed.

Local Lemma discharge {n} (xs:list (formula n)) : forall G A,
 (forall p, In p xs -> derives G p) -> derives (xs ++ G) A -> derives G A.
Proof.
 induction xs as [|p ps ih]; intros G A inputs proof; [exact proof|].
 eapply implication_elim; [apply ih; [intros;apply inputs;now right|apply implication_intro;exact proof]
 |apply inputs;now left].
Qed.

Local Lemma component {n} G (e:nat->term n) xs A :
 In A xs -> derives G (fm e (fold_right Both (Eq (N 0)(N 0)) xs)) -> derives G (fm e A).
Proof.
 induction xs as [|p tail ih];[contradiction|]. intros [<-|h] known.
 - exact (conjunction_left _ _ _ _ known).
 - apply ih;[exact h|exact (conjunction_right _ _ _ _ known)].
Qed.

Theorem from_checked {n} G (e:nat->term n) (checked:derives G(fm e Check.validator)) :
 derives G (fm e (Language.sentence (Hw.Syntax.All (Hw.Syntax.All
   (Hw.Theories.hierarchy_formula (Hw.Syntax.Var 0) (Hw.Syntax.Var 1)))))).
Proof.
 apply (discharge (map (fm e) (map expand clauses))).
 - intros p hp;apply in_map_iff in hp as (a & <- & h). eapply component;[exact h|exact checked].
 - eapply weakening;[exact (assembled n e)|]. intros x hx;apply in_or_app;now left.
Qed.

Definition site {n} (e:nat->term n) (a b:term n) := set (set e 100 b) 101 a.
Theorem at_pair {n} G (e:nat->term n) (a b:term n) (checked:derives G(fm e Check.validator))
 (a_in:derives G(less_equal a(e 0))) (b_in:derives G(less_equal b(e 0))) :
 derives G (fm (site e a b) (expand open_law)).
Proof.
 pose proof (from_checked G e checked) as law.
 change (derives G (fm e (within 100 top (within 101 top (expand open_law))))) in law.
 pose proof (all_read G e 100 _ b law) as at_b.
 pose proof (implication_elim _ _ _ _ at_b b_in) as inner.
 pose proof (all_read G (set e 100 b) 101 (Arr (Le (V 101) top) (expand open_law)) a inner) as at_a.
 exact (implication_elim _ _ _ _ at_a a_in).
Qed.

Corollary at_scope0 (physical:nat->term 0) :
 derives [] (implication (fm (fun i=>physical (S i)) Check.validator)
 (fm (fun i=>physical (S i)) (Language.sentence (Hw.Syntax.All (Hw.Syntax.All
 (Hw.Theories.hierarchy_formula (Hw.Syntax.Var 0) (Hw.Syntax.Var 1))))))).
Proof. apply implication_intro, from_checked, hypothesis; now left. Qed.

Print Assumptions from_checked.
Print Assumptions at_pair.
Print Assumptions at_scope0.
