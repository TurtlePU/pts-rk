(** Bounded computation matrices over 0, successor, addition and multiplication.
    Falsifying any particular closed instance supplies the ambient answer B.
    This covers arbitrary bounded quantifiers with nonconstant term bounds. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Bool.Bool Lists.List Lia.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeFOL RelativeR SecondOrderNumbers SecondOrderAxioms.
Import SecondOrderNumbers.
Unset Implicit Arguments.
#[local] Existing Instance functions.
#[local] Existing Instance predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Inductive expression := index (i : nat) | zero | next (x : expression)
  | add (x y : expression) | mul (x y : expression).
Fixpoint term_of x :=
  match x with index i => var i | zero => z | next t => s (term_of t)
  | add t u => SecondOrderAxioms.add (term_of t) (term_of u)
  | mul t u => SecondOrderAxioms.mul (term_of t) (term_of u) end.
Fixpoint run v x :=
  match x with index i => project (v i) | zero => 0 | next t => S (run v t)
  | add t u => run v t + run v u | mul t u => run v t * run v u end.
Inductive matrix := bot | eq_ (x y : expression) | imp (p q : matrix)
  | bounded_all (bound : expression) (p : matrix).
Fixpoint decide v p :=
  match p with
  | bot => false
  | eq_ t u => Nat.eqb (run v t) (run v u)
  | imp p q => implb (decide v p) (decide v q)
  | bounded_all t p => forallb (fun n => decide (push (num n) v) p) (seq 0 (S (run v t)))
  end.
Definition up (t : term) := Core.subst_term (fun i => var (S i)) t.
Definition below (t u : term) :=
  ex_num (eqn (SecondOrderAxioms.add (up t) (var 0)) (up u)).
Fixpoint encode p : form :=
  match p with
  | bot => Core.falsity | eq_ t u => eqn (term_of t) (term_of u)
  | imp p q => arr (encode p) (encode q)
  | bounded_all t p => all_num (arr (below (var 0) (up (term_of t))) (encode p))
  end.

Section Semantics.
Variable B : Prop.
Variable check : test.
Local Abbreviation r := (reads B check).
Local Abbreviation ev := (RelativeFOL.eval value (model B check) B).
Local Abbreviation J := (RelativeR.J B).
Lemma shifted t x v : ev (push x v) (up t) = ev v t.
Proof.
  unfold up, RelativeFOL.eval. rewrite FragmentFacts.eval_comp. apply FragmentFacts.eval_ext.
  intro i. reflexivity.
Qed.
Lemma compute v t : project (ev v (term_of t)) = run v t.
Proof.
  induction t; cbn [term_of run]; try reflexivity.
  - change (S (project (ev v (term_of t)))=S (run v t)); now rewrite IHt.
  - change (project (ev v (term_of t1)) + project (ev v (term_of t2)) = run v t1 + run v t2).
    now rewrite IHt1,IHt2.
  - change (project (ev v (term_of t1)) * project (ev v (term_of t2)) = run v t1 * run v t2).
    now rewrite IHt1,IHt2.
Qed.
Lemma inequality v t u : r v (below t u) <-> J (project (ev v t) <= project (ev v u)).
Proof.
  unfold below. rewrite exists_number. split; intro h; intros reject.
  - apply h. intros [n e]. change (J (project (ev (push (num n) v) (up t)) + n =
                                        project (ev (push (num n) v) (up u)))) in e.
    rewrite !shifted in e. apply e. intro value_eq. apply reject; lia.
  - apply h. intro leq. apply reject.
    exists (project (ev v u) - project (ev v t)). apply RelativeR.unit.
    set (n:=project (ev v u) - project (ev v t)).
    change (project (ev (push (num n) v) (up t)) + n =
            project (ev (push (num n) v) (up u))).
    rewrite !shifted. unfold n; lia.
Qed.
Lemma failed {X} (f : X -> bool) xs :
  forallb f xs = false -> exists x, In x xs /\ f x = false.
Proof.
  induction xs as [|x xs rest]; [discriminate|].
  cbn. destruct (f x) eqn:ok.
  - intro no. destruct (rest no) as (y & member & bad). exists y; auto.
  - intros _. exists x; auto.
Qed.
Theorem evaluate p : forall v,
  if decide v p then r v (encode p) else r v (encode p) -> B.
Proof.
  induction p as [|t u|p ih q jh|t p ih]; intro v.
  - exact (fun b => b).
  - cbn [decide]. destruct (Nat.eqb (run v t) (run v u)) eqn:result.
    + apply Nat.eqb_eq in result. apply RelativeR.unit.
      change (project (ev v (term_of t))=project (ev v (term_of u))). now rewrite !compute.
    + apply Nat.eqb_neq in result. intro eqv. apply eqv. intro e.
      change (project (ev v (term_of t))=project (ev v (term_of u))) in e.
      now rewrite !compute in e.
  - specialize (ih v). specialize (jh v). cbn [decide].
    destruct (decide v p), (decide v q); cbn [implb].
    + exact (fun _ => jh).
    + exact (fun fn => jh (fn ih)).
    + exact (fun _ => jh).
    + intro premise. apply explosion, ih, premise.
  - cbn [decide]. destruct (forallb _ _) eqn:result.
    + apply numbers. intros n bound.
      apply inequality in bound. rewrite shifted, compute in bound.
      change (J (n <= run v t)) in bound. destruct (le_dec n (run v t)) as [room|outside].
      * specialize (ih (push (num n) v)). rewrite forallb_forall in result.
        specialize (result n (proj2 (in_seq (S (run v t)) 0 n) ltac:(lia))).
        now rewrite result in ih.
      * apply explosion, bound. contradiction.
    + intros all. destruct (failed _ _ result) as (n & member & mismatch).
      specialize (ih (push (num n) v)). rewrite mismatch in ih.
      apply ih, (proj1 (numbers B check _ _) all n), inequality, RelativeR.unit.
      rewrite shifted, compute. apply in_seq in member. change (n <= run v t). lia.
Qed.
End Semantics.
Print Assumptions evaluate.
