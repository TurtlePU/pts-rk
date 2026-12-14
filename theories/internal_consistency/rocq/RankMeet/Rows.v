(** On the current name domain the arithmetic bit and the witnessed
    membership row determine one another, even for independent ranks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankCut Require Geometry.
From RankExt Require Endpoint.
From RankSep Require Import Rules Mask Edges Domain Filter Candidate Singleton.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition digit i a:=bin Bit(V i)(V a).
Lemma index {n} G (i a:term n) (ga:derives G(Uniform.Selector.good a))
 (bit:derives G(HierarchyTest.Graphs.bit i a)):derives G(less_equal i a).
Proof.
 pose(e:=fun j=>if PeanoNat.Nat.eqb j 0 then i else a).
 assert(p:derives G(read window e(ex 4 pair_power))) by (apply(supply window _ e G _ extract);constructor;[exact bit|constructor]).
 eapply existential_elim;[exact p|].
 match goal with |-derives (?M::?J)_=>pose(v:=here_rule J M)end.
 apply(Cut.below_twice _ (trename fsucc a)(variable fzero)(trename fsucc i));
 [apply under;rewrite <-Cut.rename_good;exact(ModelChoice.Moves.proof _ _ ga _ fsucc _ (fun F H=>in_map _ _ _ H))|exact(lhs v)|exact(lhs(rhs(rhs v)))].
Qed.
Lemma positive:seq window[named true 6 7;named true 2 3;digit 6 2](member 6 7 2 3).
Proof.
 openw 32 (meet paid(fits 3));[apply(right _ _ (bin Name(V 2)(V 3)));hyp|].
 intros n e.
 match goal with |-derives(map _ ?H)_=>
 pose(t:=mem window H (meet paid(fits 3)) ltac:(cbn;tauto) _ e);
 pose(v:=mem window H (named true 6 7) ltac:(cbn;tauto) _ e);
 pose(b:=mem window H (named true 2 3) ltac:(cbn;tauto) _ e);
 pose(d:=mem window H (digit 6 2) ltac:(cbn;tauto) _ e)end.
 rewrite read_name in v,b by discriminate.
 pose(a:=original _ _ _ _ b);pose(i:=original _ _ _ _ v).
 pose(gh:=Geometry.order_rank _ _ _ a);pose(ah:=Endpoint.band_bound _ _ _ a).
 pose(ga:=Cut.down _ _ _ gh ah);pose(ia:=index _ _ _ ga d).
 pose(gc:=good _ _ (lhs t)).
 exact(publish _ _ _ _ _ _ (lhs(lhs t))(rhs t)
  (Cut.below_twice _ _ _ _ gc(rhs t)(Cut.below_twice _ _ _ _ gh ah ia)) i a d).
Qed.
Lemma from_bit {n} G (i r a h:term n)
 (ni:derives G(name true i r))(na:derives G(name true a h))(bit:derives G(HierarchyTest.Graphs.bit i a)):
 derives G(HierarchyTest.Graphs.member i r a h).
Proof. pose(e:=fun j=>match j with 6=>i|7=>r|2=>a|_=>h end).
 apply(supply window _ e _ _ positive);repeat first[apply Forall_cons|apply Forall_nil];try rewrite read_name by discriminate;assumption.
Qed.
Print Assumptions from_bit.
