(** Combine polynomial upper bounds for the original signed terms.
    A compound or binder may select either polarity at each valuation. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder.
From Pi1Limits Require Import GroundProofCostPolynomial.
From Pi1Limits Require GroundBinderCanonical GroundBinderStatic GroundBinderInputBound GroundBinderWindow
 GroundBinderCost GroundBinderQuantifier GroundBinderAtomSize GroundBinderDecision GroundBinderClash
 GroundProofMatrix GroundBinderProposition GroundBinderEstimate GroundBinderMatrix GroundProofArguments.
Import FirstOrder.
Unset Implicit Arguments.

Definition numeral_arguments k:=
 times (constant k)(plus(times(constant(3*GroundProofArguments.coefficient))
 (times(plus(constant 1)input)(plus(constant 1)input)))(constant 2)).
Lemma numeral_run k M:run(numeral_arguments k) M=k*(3*GroundProofArguments.coefficient*(S M)^2+2).
Proof. cbn [numeral_arguments run Nat.pow];rewrite Nat.mul_1_r;reflexivity. Qed.

Definition binary {n} imp (p q:formula n) L R:=
 plus(plus(plus(plus(constant(GroundBinderProposition.four(fun a b=>nodes(GroundBinderProposition.op imp a b p q))))
 (numeral_arguments n)) L)R)(constant 2).
Lemma binary_run {n} imp (p q:formula n)L R M:
 run(binary imp p q L R) M=GroundBinderCost.joins imp p q (run L)(run R) M.
Proof. unfold binary,GroundBinderCost.joins;cbn [run];rewrite numeral_run;reflexivity. Qed.
Definition raised_input {n} (b:FirstOrder.term n):= plus input(proj1_sig(GroundBinderAtomSize.magnitude b)).
Lemma raised_run {n}(b:FirstOrder.term n) M:run(raised_input b)M=M+GroundBinderEstimate.magnitude b M.
Proof. unfold raised_input;cbn [run];f_equal;apply(proj2_sig(GroundBinderAtomSize.magnitude b)). Qed.

Definition binder_majorant:=forall n (p:formula(S n))(b:FirstOrder.term n) L,
 {P:poly|forall M,GroundBinderWindow.W p b M (run L M)<=run P M}.
Lemma weaken {n p} (prog:@GroundBinderDecision.program n p) F E
 (paid:GroundBinderCost.affordable prog F)(le:forall M,F M<=E M):
 GroundBinderCost.affordable prog E.
Proof. intros v M fit;exact(Nat.le_trans _ _ _ (paid v M fit)(le M)). Qed.
Lemma binder (bound:binder_majorant) n (p:formula(S n)) b (sub:GroundBinderDecision.program p) every L
 (paid:GroundBinderCost.affordable sub (run L)) :
 {P:poly|GroundBinderCost.affordable (GroundBinderQuantifier.run p b sub every)(run P)}.
Proof.
 destruct(bound _ p b (compose L (raised_input b)))as[P room];exists P.
 eapply weaken;[exact(GroundBinderInputBound.quantified _ p b sub every _ paid)|].
 intro M;specialize(room M);rewrite substitution,raised_run in room;exact room.
Qed.
Definition compile (bound:binder_majorant) {n}(p:formula n)(syntax:GroundProofMatrix.bounded p):
 {P:poly | GroundBinderCost.affordable(GroundBinderCanonical.compile p syntax)(run P)}.
Proof.
 induction syntax as[n x y|n x y|n|n p q s l t r|n p q s l t r|n b p s body|n b p s body].
 - eexists;apply(GroundBinderStatic.atom_price false).
 - eexists;apply(GroundBinderStatic.atom_price true).
 - exists(constant(nodes(lam DirectRCodes.Codes.Bottom (@DirectRCodes.Codes.V0 0))));apply GroundBinderCost.bottom.
 - destruct l as[L left],r as[R right];exists(binary true p q L R).
   eapply weaken;[exact(GroundBinderCost.compound _ _ _ _ true _ _ left right)|].
   intro;rewrite binary_run;reflexivity.
 - destruct l as[L left],r as[R right];exists(binary false p q L R).
   eapply weaken;[exact(GroundBinderCost.compound _ _ _ _ false _ _ left right)|].
   intro;rewrite binary_run;reflexivity.
 - destruct body as[L paid];apply(binder bound _ p b _ true L paid).
 - destruct body as[L paid];apply(binder bound _ p b _ false L paid).
Defined.

Definition negative (p:formula 3) L:=plus(constant(3+nodes(GroundBinderClash.classifier p)))
 (plus L (numeral_arguments 3)).
Lemma negative_run p L M:run(negative p L)M=GroundBinderStatic.negative_price p (run L) M.
Proof. unfold negative,GroundBinderStatic.negative_price;cbn [run];rewrite numeral_run;lia. Qed.
Print Assumptions compile.
