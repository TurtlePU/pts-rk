(** Decide a bit at numeral arguments in R. The negative direction has to
    eliminate arbitrary witnesses for the two unbounded table parameters. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From UniformTest Require Order.
From HierarchyTest Require Graphs Arithmetic Readback.
From RankWitness Require StandardBits.
From RankExt Require Powers.
Import FirstOrder FunctionalSyntax.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Abbreviation rank := Readback.rank.
Theorem absent {n} G i a (miss:~FiniteCodes.member i a):
 @derives n G(neg(Graphs.bit(num i)(num a))).
Proof.
 pose(v:=fun j=>if j=?16 then a else i).
 assert(proof:rejects v Graphs.bit_template).
 { apply bounded_excludes;[discriminate|intros p P].
   destruct(Nat.eq_dec p(2^i))as[->|wrong];[|apply refutes_l,Powers.reject_table;exact wrong].
   apply refutes_r,bounded_excludes;[discriminate|intros q Q].
   apply bounded_excludes;[discriminate|intros r R].
   destruct(Nat.le_gt_cases (S r)(2^i))as[rem|wrong];[|apply refutes_l,le_no;exact wrong].
   apply refutes_r,eq_no. change(a<>S(q+q)*2^i+r).
   intro value;apply miss,(proj1(Arithmetic.bit_exact v)).
   exists (2^i);split;[exact P|]. split;[apply Arithmetic.power_exact;reflexivity|].
   exists q;split;[exact Q|]. exists r;split;[exact R|];split;assumption. }
 unfold Graphs.bit. eapply eq_ind_r;[exact(proof n G)|].
 f_equal;apply fm_ext;intro j;unfold names,v;destruct(j=?16);reflexivity.
Qed.
Theorem present_edge {n} G i a (bit:FiniteCodes.member i a):
 @derives n G(Graphs.member(num i)(num(rank i))(num a)(num(rank a))).
Proof. apply conjunction_intro;[apply(Order.named_member _ _ (rank i));[apply equality_refl|
 exact(proj1(proj1(Readback.tier_member _ _)bit))]|apply disjunction_right,StandardBits.bit_ground,bit]. Qed.
Theorem absent_edge {n} G i a (miss:~FiniteCodes.member i a):
 @derives n G(neg(Graphs.member(num i)(num(rank i))(num a)(num(rank a)))).
Proof.
 apply implication_intro. match goal with |-derives (?M::?J)_=>pose(edge:=here_rule J M)end.
 destruct(Nat.lt_ge_cases (rank i)(rank a))as[lt|weak].
 - assert(apart:a<>rank a)by(intro eq;apply miss,(proj2(Readback.tier_member _ _));auto).
   eapply disjunction_elim;[exact(conjunction_right _ _ _ _ edge)| |];
   eapply implication_elim;[exact(theory _ _ _ (ax_neq _ _ apart))|apply here_rule|apply absent,miss|apply here_rule].
 - destruct(Nat.eq_dec(rank i)(rank a))as[eq|ne].
   + eapply implication_elim;[exact(conjunction_right _ _ _ _ (conjunction_left _ _ _ _ edge))|rewrite eq;apply equality_refl].
   + eapply implication_elim;[apply (above_bound _ (rank i) (rank a));lia|exact(conjunction_left _ _ _ _ (conjunction_left _ _ _ _ edge))].
Qed.
Definition difference a b := Nat.log2(Nat.lxor a b).
Lemma different_bit a b (ne:a<>b):Nat.testbit a (difference a b)<>Nat.testbit b (difference a b).
Proof.
 assert(nonzero:Nat.lxor a b<>0).
 { intro z;apply ne,Nat.bits_inj;intro i.
   pose proof(Nat.lxor_spec a b i)as bit;rewrite z,Nat.bits_0 in bit.
   destruct(Nat.testbit a i),(Nat.testbit b i);cbn in bit;congruence. }
 pose proof(Nat.bit_log2 (Nat.lxor a b) ltac:(lia))as bit.
 unfold difference;rewrite Nat.lxor_spec in bit.
 destruct(Nat.testbit a _),(Nat.testbit b _);cbn in bit;congruence.
Qed.
Print Assumptions absent_edge.
Print Assumptions different_bit.
