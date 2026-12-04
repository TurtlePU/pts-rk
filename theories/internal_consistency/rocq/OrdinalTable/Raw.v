From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From AppendixA Require FiniteCodes.
From ModelData Require Table Auxiliary.
From Uniform Require Validation.
Definition test k i a := (i <=? k) && (a =? FiniteCodes.ordinal i).
Definition payload k := Table.payload k (test k).
Definition fields k j := match j with
 | 0 => k | 9 => payload k | S i => Auxiliary.fields k i
 end.
Lemma budget k : payload k <= Table.bill k.
Proof. apply Table.payload_bound. Qed.
Lemma height k : k <= Table.top k.
Proof.
 apply Table.top_spec. unfold Table.size. induction k as [|k ih]; [cbn;lia|].
 pose proof (FiniteCodes.tower_step (S k));lia.
Qed.
Lemma fits k i : i <= k -> FiniteCodes.ordinal i <= Table.top k.
Proof.
 intro ik;apply Table.top_spec;unfold Table.size. eapply Nat.lt_le_trans;
 [apply FiniteCodes.ordinal_bound|apply FiniteCodes.tower_mono;lia].
Qed.
Lemma ord k i a (ik:i<=k) (atop:a<=Table.top k) :
 Validation.entry (Table.period k) (payload k) i a <-> a=FiniteCodes.ordinal i.
Proof.
 unfold Validation.entry,payload;rewrite Table.read.
 - unfold test;rewrite andb_true_iff,Nat.leb_le,Nat.eqb_eq;tauto.
 - apply Table.top_spec;pose proof(height k);lia.
 - now apply Table.top_spec.
Qed.
Lemma mem k z a (ztop:z<=Table.top k)(atop:a<=Table.top k) :
 Validation.entry (Table.period k) (Table.membership k) z a <-> FiniteCodes.member z a.
Proof.
 unfold Validation.entry,Table.membership;rewrite Table.read;[reflexivity|now apply Table.top_spec|now apply Table.top_spec].
Qed.
