(** Install the genuine finite diagram at the primitive atoms and the
    quantifier domain of the shared object-R selector. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From Robinson Require ModelDiagram.
From UniformLogic Require Branch.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.

Definition finite k :=
  Branch.Scheme (fun n x => @less_equal n x (numeral (Nat.pred (FiniteCodes.tower (S k)))))
                (@ModelDiagram.compile k).

Theorem literal k p : forall n (env : nat -> term n),
  Branch.translate (finite k) env p = ModelDiagram.compile k env p.
Proof.
  induction p; intros n' env; try reflexivity.
  - cbn [Branch.translate ModelDiagram.compile]. now rewrite IHp1, IHp2.
  - cbn [Branch.translate ModelDiagram.compile]. now rewrite IHp.
  - cbn [Branch.translate ModelDiagram.compile]. now rewrite IHp.
Qed.

Definition origin {n} (_ : nat) : term n := zero.
Definition sentence s l r p := Branch.translate (Branch.mix s l r) (@origin 0) p.
Local Definition rho k (_ : nat) := FiniteModel.base k.

Lemma at_level k p :
  Branch.translate (finite k) origin p = ModelDiagram.sentence k (rho k) p.
Proof. rewrite literal. reflexivity. Qed.

Theorem from_H s i j p (proof : Theories.Provable Theories.TH p) :
  derives [] (sentence s (finite i) (finite j) p).
Proof.
  apply Branch.merge.
  all: apply Branch.under; rewrite at_level;
  apply (proj1 (ModelDiagram.fixed_level_diagram _ _ _));
  eapply HSetoidSemantics.hs_provable_sound; [apply FiniteModel.base_model|exact proof].
Qed.
Print Assumptions literal.
Print Assumptions from_H.
