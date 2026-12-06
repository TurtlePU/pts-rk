(** Decode an arbitrary carrier element produced by a graph recurrence.
    A named ordinal in V_(k+1) has index at most k, including when its
    name was recovered from a recurrence rather than supplied as input. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidFacts HSetoidScopedSemantics HFullNatGraphs.
From AppendixA Require Import FiniteCodes FiniteModel.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable ZeroGraphs.
Import ListNotations.
Unset Implicit Arguments.
Module F := FiniteModel.

Lemma tower_below_ordinal n : tower n <= ordinal n.
Proof.
 induction n as [|n ih];[reflexivity|]. apply Nat.le_ngt;intro small.
 pose proof (proj1(low_bits(ordinal(S n))(tower n))small (ordinal n)
   (proj2(ordinal_succ n (ordinal n))(or_introl eq_refl)));lia.
Qed.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Lemma fits a i (name:Atoms.names k a i):i<=k.
Proof.
 destruct (Nat.le_gt_cases i k) as [ok|large];[assumption|].
 pose proof(tower_mono (S k) i large). pose proof(tower_below_ordinal i).
 pose proof(F.bound k a);unfold Atoms.names in name;lia.
Qed.

Lemma read_members a code
 (small:forall i,member i code -> i<tower(S k))
 (read:forall z:F.element k, F.inc k z a <-> member(F.val k z)code):
 F.val k a=code.
Proof.
 apply Nat.bits_inj;intro i.
 assert(row: member i (F.val k a) <-> member i code).
 { destruct(Nat.lt_ge_cases i (tower(S k))) as [inside|outside].
   - specialize(read(F.box k i));unfold F.inc in read;now rewrite F.unbox in read by assumption.
   - split;intro h;[pose proof(member_smaller _ _ h);pose proof(F.bound k a)|specialize(small i h)];lia. }
 unfold member in row;destruct(Nat.testbit (F.val k a) i),(Nat.testbit code i);intuition congruence.
Qed.

Lemma empty_name a (empty:hss_empty M a):Atoms.names k a 0.
Proof.
 apply read_members;cbn [ordinal];unfold member;intros;rewrite ?Nat.bits_0 in *;try discriminate.
 split;[intro inside;exfalso;exact(empty _ inside)|discriminate].
Qed.
Lemma successor_name a c i (name:Atoms.names k a i)(step:hss_successor M a c):
 Atoms.names k c (S i).
Proof.
 unfold Atoms.names in *. apply read_members.
 - intros j present;apply ordinal_succ in present as [->|prev];pose proof(F.bound k a);
   [lia|pose proof(member_smaller _ _ prev);lia].
 - intro z;rewrite ordinal_succ.
   rewrite (step z). change (z=a \/ F.inc k z a <-> F.val k z=ordinal i \/ member(F.val k z)(ordinal i)).
   unfold F.inc;rewrite <-name. split;intros [eq|inside];auto using F.ext;subst;auto.
Qed.

Lemma one_name c : hfg_one M c -> Atoms.names k c 1.
Proof.
 change (hs_formula_denote M (hs_slots M [c])
  (Ex(And(empty(Var 0))(successor(Var 0)(Var 1)))) -> Atoms.names k c 1).
 rewrite F.den_ex;intros [a both]. apply F.den_and in both as [none succ].
 apply hss_empty_denote in none. apply Ordinals.successor in succ.
 exact(successor_name a c 0 (empty_name a none) succ).
Qed.
End Level.
Print Assumptions fits.
Print Assumptions successor_name.
