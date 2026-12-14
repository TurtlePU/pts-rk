From Stdlib Require Import List Bool PeanoNat.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk.MM0Compiler.Explicit Require PortEvidence CallFrame.
Import ListNotations.
Import ReleaseMeaning.

(** Private atoms in an independently supplied public definition can have
    different spellings. Compare the public sequent at its declared formal
    dependencies and transport the original typing judgment to that sequent. *)
Definition parameters_dec (a b:list parameter):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition compare ds a b:= (sort_id a=?sort_id b) && ScopedAlpha.equivalent ds (syntax a) (syntax b).
Definition matches c d:=ArenaChecks.same parameters_dec (parameters c) (parameters d) &&
 ArenaChecks.both (compare (deps c)) (map (arena c) (hypotheses c)) (map (arena d) (hypotheses d)) &&
 compare (deps c) (arena c (conclusion c)) (arena d (conclusion d)).
Lemma formulas n car op pr c d w a b :parameters c=parameters d->compare (deps c) a b=true->
 assertion n car op pr c w a=assertion n car op pr d w b.
Proof. intros P;unfold compare;rewrite andb_true_iff,Nat.eqb_eq;intros [S E].
 unfold assertion,val;rewrite S,(ScopedAlpha.read_alpha _ _ _ E n car op (families n w) n (fun i=>var i) (atoms n w)).
 unfold deps;now rewrite P. Qed.
Theorem sequent n car op pr c d w : matches c d=true->
 map (classifier n car op pr c w) (hypotheses c)=map (classifier n car op pr d w) (hypotheses d) /\
 classifier n car op pr c w (conclusion c)=classifier n car op pr d w (conclusion d).
Proof. unfold matches;rewrite !andb_true_iff,ArenaChecks.same_spec;intros [[P A] G].
 split;[|apply formulas;assumption]. unfold classifier;rewrite <-(map_map (arena c) (assertion n car op pr c w) (hypotheses c)),
 <-(map_map (arena d) (assertion n car op pr d w) (hypotheses d));
 apply ArenaChecks.all_pairs in A;induction A;cbn;[reflexivity|f_equal;auto using formulas]. Qed.
Theorem public_judgment n G car op pr c d w (realization:Term nat n) :
 matches c d=true->@typ nat RankSorts n G realization (classifier n car op pr c w (conclusion c))->
 @typ nat RankSorts n G realization (classifier n car op pr d w (conclusion d)).
Proof. intros A;rewrite (proj2 (sequent n car op pr c d w A));auto. Qed.
Print Assumptions sequent.
Print Assumptions public_judgment.
