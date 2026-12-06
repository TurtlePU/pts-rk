(** Interpret number and set variables, including impredicative comprehension,
    in the original classical first-order deduction library. The answer B may
    vary with the particular requested numerical output. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Vectors.Vector.
From Hw Require FOLBridgeSyntax.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeFOL RelativeR.
Unset Implicit Arguments.

Inductive operation := zero | next | plus | times.
Inductive predicate := number | collection | equal | belongs | accepts.
Definition functions : Core.funcs_signature :=
  {| Core.syms := operation;
     Core.ar_syms := fun f => match f with zero => 0 | next => 1 | _ => 2 end |}.
Definition predicates : Core.preds_signature :=
  {| Core.preds := predicate;
     Core.ar_preds := fun r => match r with number | collection => 1 | accepts => 4 | _ => 2 end |}.
#[local] Existing Instance functions.
#[local] Existing Instance predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.
Definition term := @Core.term functions.
Definition form := @Core.form functions predicates Core.FragmentSyntax.frag_operators Core.falsity_on.
Definition one {X} := @FOLBridgeSyntax.h_vec1 X.
Definition two {X} := @FOLBridgeSyntax.h_vec2 X.
Definition four {X} (a b c d : X) := Vector.cons X a 3 (Vector.cons X b 2 (two c d)).
Definition var : nat -> term := Core.var.
Definition z : term := Core.func zero (Vector.nil _).
Definition s (t : term) : term := Core.func next (one t).
Definition app (f : operation) (t : Vector.t term (Core.ar_syms f)) : term := Core.func f t.
Definition eqn (t u : term) : form := Core.atom equal (two t u).
Definition mem (t u : term) : form := Core.atom belongs (two t u).
Definition arr (p q : form) : form := Core.bin Core.FragmentSyntax.Impl p q.
Definition neg (p : form) := arr p Core.falsity.
Definition conj (p q : form) := neg (arr p (neg q)).
Definition iff_ (p q : form) := conj (arr p q) (arr q p).
Definition all_num (p : form) : form :=
  Core.quant Core.FragmentSyntax.All (arr (Core.atom number (one (var 0))) p).
Definition all_set (p : form) : form :=
  Core.quant Core.FragmentSyntax.All (arr (Core.atom collection (one (var 0))) p).
Definition ex_num (p : form) := neg (all_num (neg p)).
Definition ex_set (p : form) := neg (all_set (neg p)).

Inductive value : Type := num (n : nat) | subset (P : nat -> Prop).
Definition project x := match x with num n => n | subset _ => 0 end.
Definition arithmetic f : Vector.t value (Core.ar_syms f) -> value :=
  match f with
  | zero => fun _ => num 0
  | next => fun v => num (S (project (Vector.hd v)))
  | plus => fun v => num (project (Vector.hd v) + project (Vector.hd (Vector.tl v)))
  | times => fun v => num (project (Vector.hd v) * project (Vector.hd (Vector.tl v)))
  end.
Definition test := nat -> nat -> nat -> nat -> bool.
Definition atom (check : test) r : Vector.t value (Core.ar_preds r) -> Prop :=
  match r with
  | number => fun v => match Vector.hd v with num _ => True | _ => False end
  | collection => fun v => match Vector.hd v with subset _ => True | _ => False end
  | equal => fun v => project (Vector.hd v) = project (Vector.hd (Vector.tl v))
  | belongs => fun v => match Vector.hd (Vector.tl v) with
      | subset P => P (project (Vector.hd v)) | num _ => False end
  | accepts => fun v => check (project (Vector.hd v)) (project (Vector.hd (Vector.tl v)))
       (project (Vector.hd (Vector.tl (Vector.tl v))))
       (project (Vector.hd (Vector.tl (Vector.tl (Vector.tl v))))) = true
  end.
Definition model B check : @FragmentCore.interp functions predicates value :=
  {| FragmentCore.i_func := arithmetic;
     FragmentCore.i_atom := fun r v => RelativeR.J B (atom check r v) |}.
Definition reads B check v (p : form) := RelativeFOL.truth value (model B check) B v p.
Definition push (x : value) v := Core.scons x v.

Section Semantics.
Variable B : Prop.
Variable check : test.
Local Abbreviation r := (reads B check).
Local Abbreviation J := (RelativeR.J B).
Lemma all_stable : RelativeFOL.stable value (model B check) B.
Proof.
  apply RelativeFOL.atom_stable. intros symbol args.
  change (J (J (atom check symbol args)) -> J (atom check symbol args)).
  unfold RelativeR.J; tauto.
Qed.
Lemma stable v p : J (r v p) -> r v p.
Proof. apply all_stable. Qed.
Lemma explosion v p : B -> r v p.
Proof. intro answer; apply stable. intros _; exact answer. Qed.
Lemma numbers v p : r v (all_num p) <-> forall n, r (push (num n) v) p.
Proof.
  split; [intros all n; apply (all (num n)); apply RelativeR.unit; exact I|].
  intros all [n|P] sorted.
  - apply all.
  - apply explosion. apply sorted. contradiction.
Qed.
Lemma sets v p : r v (all_set p) <-> forall P, r (push (subset P) v) p.
Proof.
  split; [intros all P; apply (all (subset P)); apply RelativeR.unit; exact I|].
  intros all [n|P] sorted.
  - apply explosion. apply sorted. contradiction.
  - apply all.
Qed.
Lemma exists_number v p : r v (ex_num p) <-> J (exists n, r (push (num n) v) p).
Proof.
  unfold ex_num. change ((r v (all_num (neg p)) -> B) <-> J (exists n, r (push (num n) v) p)).
  rewrite numbers. change (((forall n, r (push (num n) v) p -> B) -> B) <-> J (exists n, r (push (num n) v) p)).
  unfold RelativeR.J; firstorder.
Qed.
Lemma exists_set v p : r v (ex_set p) <-> J (exists P, r (push (subset P) v) p).
Proof.
  unfold ex_set. change ((r v (all_set (neg p)) -> B) <-> J (exists P, r (push (subset P) v) p)).
  rewrite sets. change (((forall P, r (push (subset P) v) p -> B) -> B) <-> J (exists P, r (push (subset P) v) p)).
  unfold RelativeR.J; firstorder.
Qed.
Lemma both v p q : r v (conj p q) <-> r v p /\ r v q.
Proof.
  change (((r v p -> r v q -> B) -> B) <-> r v p /\ r v q).
  split; [intro h; split; apply stable; unfold RelativeR.J; tauto|tauto].
Qed.
Lemma same v p q : r v (iff_ p q) <-> (r v p <-> r v q).
Proof. unfold iff_; rewrite both; reflexivity. Qed.
Lemma lifted v p f :
  r v (Core.subst_form (fun i => var (f i)) p) <-> r (fun i => v (f i)) p.
Proof. apply RelativeFOL.subst. Qed.
End Semantics.
