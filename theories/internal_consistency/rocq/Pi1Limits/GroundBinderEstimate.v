(** The costs of a ground evaluation for fixed syntax are polynomial
    expressions in a common numeric input bound. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRProofs DirectRFoundations.
From Pi1Limits Require Import GroundDegree GroundDegreeShape GroundDegreeStock GroundDegreeArithmetic
 GroundBinderValue.
From Pi1Limits Require GroundDegreeBoundedSizeLeaves GroundProofAtoms.
Import ListNotations Codes Foundations.
Local Abbreviation L:=GroundDegreeBoundedSizeLeaves.library.
Local Abbreviation stock_nodes:=GroundDegreeBoundedSizeLeaves.stock.
Local Abbreviation value:=GroundProofAtoms.value.
Unset Implicit Arguments.

Definition library:=Law_mul_congr::GroundDegreeStock.stock.
Definition bound:=fold_right Nat.max 0 (map (@stamp 0) library).
Lemma max_member (xs:list nat) x:In x xs->x<=fold_right Nat.max 0 xs.
Proof.
 induction xs as[|a rest ih];cbn [In fold_right];[tauto|intros [<-|ins];[apply Nat.le_max_l|]].
 exact(Nat.le_trans _ _ _ (ih ins)(Nat.le_max_r _ _)).
Qed.
Lemma stamp_tree t:applications library t->stamp t<=bound.
Proof.
 intros tr;induction tr;[|apply Nat.max_lub;assumption].
 apply max_member,in_map,H.
Qed.
Lemma widen t:applications GroundDegreeStock.stock t->applications library t.
Proof. induction 1;[apply constant;now right|apply apply_two;assumption]. Qed.
Ltac stock_tree :=
 lazymatch goal with
 | |- applications library (app _ _) => apply apply_two;stock_tree
 | |- applications library (numeral _) => apply widen,GroundDegreeArithmetic.numbers
 | |- applications library (observed_numeral _) => apply widen,GroundDegreeArithmetic.observations
 | |- applications library (Kernel.observed_numeral _) => apply widen,GroundDegreeArithmetic.observations
 | |- applications library (Kernel.ground_add_proof _ _) => apply widen,GroundDegreeArithmetic.addition_tree
 | |- applications library (Kernel.ground_mul_proof _ _) => apply widen,GroundDegreeArithmetic.multiplication_tree
 | |- applications library ?t => first [assumption|apply constant;let xs:=eval unfold library, GroundDegreeStock.stock in library in GroundDegreeArithmetic.member t xs]
 end.
Lemma tree {k} v (t:FirstOrder.term k):
 applications library(raw v t) /\ applications library(observation v t) /\ applications library(witness v t).
Proof.
 induction t;repeat match goal with H:_ /\ _ |- _ =>destruct H end;
 cbn [raw observation witness binary];repeat split;
 cbv beta iota zeta delta [binary dS dA dM gS gA gM eR eT eSucc eAdd eMul apps fold_left];
 stock_tree.
Qed.

Definition basic A:=S(3*A+A*A).
Fixpoint magnitude {k} (t:FirstOrder.term k) M:=
 match t with FirstOrder.variable _|FirstOrder.zero=>S M |FirstOrder.successor x=>S(magnitude x M)
 |FirstOrder.addition x y|FirstOrder.multiplication x y=>basic(magnitude x M+magnitude y M)end.
Lemma magnitude_ok {k} v (t:FirstOrder.term k) M (fit:forall i,v i<=M):value v t<=magnitude t M.
Proof. induction t;cbn [value magnitude];unfold basic;try specialize(fit f);nia. Qed.

(** The sum of the three resource bounds below bounds each one separately.
    [leaf] pays all numeral, observation and arithmetic certificates used at
    a single constructor. *)
Definition leaf M:= 1+stock_nodes+GroundDegreeBoundedSizeLeaves.numerals M+
 GroundDegreeBoundedSizeLeaves.observed M+GroundDegreeBoundedSizeLeaves.sums M+
 GroundDegreeBoundedSizeLeaves.products M.
Fixpoint budget {k}(t:FirstOrder.term k) M:=
 let a:=leaf(magnitude t M) in match t with
 |FirstOrder.variable _|FirstOrder.zero=>256*a
 |FirstOrder.successor x=>256*(1+a+budget x M)
 |FirstOrder.addition x y|FirstOrder.multiplication x y=>256*(1+a+budget x M+budget y M)
 end.
Lemma leaves i j M (m:i+j+i*j<=M):
 nodes(numeral i)<=leaf M /\ nodes(observed_numeral i)<=leaf M /\
 nodes(Kernel.ground_add_proof i j)<=leaf M /\ nodes(Kernel.ground_mul_proof i j)<=leaf M.
Proof.
 pose proof(GroundDegreeBoundedSizeLeaves.numeral_bound i M ltac:(lia)).
 pose proof(GroundDegreeBoundedSizeLeaves.observed_bound i M ltac:(lia)).
 pose proof(GroundDegreeBoundedSizeLeaves.sum_bound i j M ltac:(lia)).
 pose proof(GroundDegreeBoundedSizeLeaves.product_bound i j M m).
 assert(hi:S i<=S M)by lia.
 assert(sa:S i*GroundDegreeBoundedSizeLeaves.frame M<=GroundDegreeBoundedSizeLeaves.sums M)
  by exact(Nat.mul_le_mono_r _ _ _ hi).
 assert(mu:S i*(GroundDegreeBoundedSizeLeaves.frame M+GroundDegreeBoundedSizeLeaves.sums M)<=GroundDegreeBoundedSizeLeaves.products M)
  by exact(Nat.mul_le_mono_r _ _ _ hi).
 unfold leaf;repeat split;lia.
Qed.
Print Assumptions tree.
