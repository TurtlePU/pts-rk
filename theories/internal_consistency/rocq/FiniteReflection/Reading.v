(** The three parameters are the last admitted code, the table period and
    its payload. The assignment is a word in base [1 + top]. Only atomic
    H formulas are looked up. Every logical connective is interpreted. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From Robinson Require ModelDiagram.
From ModelData Require Lookup.
From ModelTruth Require Table.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Definition push {n} (top x env : term n) :=
  addition x (multiplication env (successor top)).
Definition raise {n} (t : term n) := trename fsucc t.
Fixpoint read {n} (top period data env : term n) (p : H.formula) : formula n :=
  match p with
  | H.Imp a b => implication (read top period data env a) (read top period data env b)
  | H.Not a => neg (read top period data env a)
  | H.All a => universal (implication (less_equal (variable fzero) (raise top))
      (read (raise top) (raise period) (raise data)
            (push (raise top) (variable fzero) (raise env)) a))
  | atom => Lookup.row period data (numeral (Table.id atom)) env
  end.

Lemma lift_term {m n} (s : Fin m -> term n) (t : term m) :
  tsubst (lift_sub s) (raise t) = raise (tsubst s t).
Proof. apply ModelDiagram.lift_term. Qed.

Lemma read_sub p : forall {m n} (s : Fin m -> term n) top c b e,
 fsubst s (read top c b e p) = read (tsubst s top) (tsubst s c) (tsubst s b) (tsubst s e) p.
Proof.
 induction p; intros; cbn [read fsubst neg];
 try (rewrite Lookup.row_sub, subst_numeral; reflexivity);
 try (rewrite IHp1, IHp2;reflexivity); try (rewrite IHp;reflexivity).
 rewrite IHp. unfold push; cbn [tsubst]; now rewrite !lift_term.
Qed.

Lemma body_at {n} (top c b e x : term n) p :
 instantiate (read (raise top) (raise c) (raise b)
                 (push (raise top) (variable fzero) (raise e)) p) x =
 read top c b (push top x e) p.
Proof. unfold instantiate; rewrite read_sub. unfold raise,push; cbn [tsubst lift_sub fin_match].
 now rewrite !instance_shift_term. Qed.

(** A guard is the tree of axiom leaves actually needed at a proof line. *)
Inductive guard := leaf (a : H.formula) | fork (g h : guard) | bind (g : guard).
Fixpoint test {n} (top c b env : term n) g : formula n :=
 match g with
 | leaf a => read top c b env a
 | fork l r => conjunction (test top c b env l) (test top c b env r)
 | bind l => universal (implication (less_equal (variable fzero) (raise top))
     (test (raise top) (raise c) (raise b) (push (raise top) (variable fzero) (raise env)) l))
 end.

Definition close (g : guard) (p : H.formula) : formula 0 :=
  universal (universal (universal
    (let top := variable (fsucc (fsucc fzero)) in
     let c := variable (fsucc fzero) in let b := variable fzero in
     implication (test top c b zero g) (read top c b zero p)))).

Lemma test_sub g : forall {m n} (s : Fin m -> term n) top c b e,
 fsubst s (test top c b e g) = test (tsubst s top) (tsubst s c) (tsubst s b) (tsubst s e) g.
Proof.
 induction g; intros; cbn [test fsubst]; [apply read_sub|now rewrite IHg1, IHg2|].
 rewrite IHg. unfold push; cbn [tsubst]; now rewrite !lift_term.
Qed.
