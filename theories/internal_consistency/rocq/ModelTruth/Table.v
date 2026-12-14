(** Truth and prefix acceptance use the same binary row representation as
    the finite diagram. Keys are the literal Hw binary formula codes. *)
From Stdlib Require Import Arith.PeanoNat PArith.PArith Lists.List Lia.
From Hw Require BinaryCodec SyntaxCodec Syntax Theories HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From Fragments Require CodedFragments.
From HierarchyTest Require Arithmetic.
From ModelData Require Table Lookup.
From ModelTruth Require Assignment.
Import ListNotations.
Module H := Hw.Syntax.
Module M := AppendixA.FiniteModel.
Module Data := ModelData.Table.

Definition id p := Pos.to_nat (BinaryCodec.tree_code (SyntaxCodec.enc_formula p)).
Definition decode i :=
 match BinaryCodec.decode_code (Pos.of_nat i) with
 | Some t => SyntaxCodec.dec_formula t | None => None end.
Lemma decode_id p : decode (id p) = Some p.
Proof. unfold id,decode; now rewrite Pos2Nat.id,BinaryCodec.tree_code_roundtrip,SyntaxCodec.formula_decode_encode. Qed.
Lemma id_inj p q : id p = id q -> p = q.
Proof. intro e; apply (f_equal decode) in e; rewrite !decode_id in e; congruence. Qed.

Definition den k e p := HSetoidSemantics.hs_formula_denote (M.model k) (Assignment.get k e) p.
Definition truth k i e := match decode i with
 | Some p => if M.sat_dec k p (Assignment.get k e) then true else false
 | None => false end.
Definition accepted i j := match CodedFragments.axiom_at i with
 | Some p => id p =? j | None => false end.
Lemma actual k p e : truth k (id p) e = true <-> den k e p.
Proof. unfold truth;rewrite decode_id;destruct (M.sat_dec k p (Assignment.get k e)); unfold den;intuition discriminate. Qed.
Lemma axiom_id i p : accepted i (id p) = true <-> CodedFragments.axiom_at i = Some p.
Proof. unfold accepted. destruct (CodedFragments.axiom_at i) as [q|];[rewrite Nat.eqb_eq|];split;intro h;try discriminate.
 - now apply id_inj in h;subst.
 - congruence.
Qed.

(** Include all subformulas at the assignment widths reached in their actual
    occurrences. Crossing All adds one digit. *)
Fixpoint room k d p :=
 let here := Nat.max (id p) (Data.size k ^ d) in
 match p with
 | H.Imp a b => Nat.max here (Nat.max (room k d a) (room k d b))
 | H.Not a => Nat.max here (room k d a)
 | H.All a => Nat.max here (room k (S d) a)
 | _ => here end.
Lemma here k d p : Nat.max (id p) (Data.size k ^ d) <= room k d p.
Proof. destruct p;cbn [room];lia. Qed.
Definition required k i := match CodedFragments.axiom_at i with
 | Some p => room k (Assignment.slots p) p | None => 0 end.
Definition window k := Nat.max k (fold_right Nat.max 0 (map (required k) (seq 0 (S k)))).
Lemma available k i : i <= k -> required k i <= window k.
Proof.
 intros small. unfold window. eapply Nat.le_trans; [|apply Nat.le_max_r].
 assert (h : In (required k i) (map (required k) (seq 0 (S k)))).
 { apply in_map,in_seq; lia. }
 assert (bound : forall (xs:list nat) x, In x xs -> x <= fold_right Nat.max 0 xs).
 { intros xs; induction xs as [|a xs ih]; intros x Hx; [contradiction|].
   destruct Hx as [<-|inside]; cbn; [lia|specialize (ih x inside);lia]. }
 now apply bound.
Qed.
Lemma ceiling j : j < Data.size j.
Proof. unfold Data.size. pose proof (Arithmetic.height_le j); pose proof (FiniteCodes.tower_step j);lia. Qed.
Definition period k := Data.period (window k).
Definition truths k := Data.payload (window k) (truth k).
Definition axioms k := Data.payload (window k) accepted.
Definition fee k := Data.bill (window k).
Lemma funded k : period k <= fee k /\ truths k <= fee k /\ axioms k <= fee k.
Proof. unfold period,truths,axioms,fee; split;[unfold Data.bill;lia|split;apply Data.payload_bound]. Qed.
Print Assumptions actual.
Print Assumptions available.
