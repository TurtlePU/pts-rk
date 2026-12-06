(** Price both prefixes of a bounded quantifier by a single polynomial in
    the outer input. The supplied row price is evaluated at that input. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder.
From Pi1Limits Require GroundBinderWindow GroundBinderAtomSize GroundBinderEstimate
 GroundDegreeBoundedSize GroundDegreeBoundedSizeBudget GroundDegreeBoundedSizeLeaves
 GroundDegreeObservationSize GroundDegreeTableSize GroundBinderClosed GroundProofArguments.
From Pi1Limits Require Import GroundProofCostPolynomial.
Import DirectRKernel.Core Structural Codes FirstOrder.
Unset Implicit Arguments.

Fixpoint power (p:poly) e:poly :=
 match e with 0=>constant 1 | S d=>times p (power p d) end.
Lemma power_run p e M: run(power p e)M=(run p M)^e.
Proof. induction e;cbn [run power Nat.pow];congruence. Qed.

Lemma add_bound a b p q M: a<=run p M -> b<=run q M -> a+b<=run(plus p q)M.
Proof. apply Nat.add_le_mono. Qed.
Lemma mul_bound a b p q M: a<=run p M -> b<=run q M -> a*b<=run(times p q)M.
Proof. apply Nat.mul_le_mono. Qed.
Lemma max_bound a b p q M: a<=run p M -> b<=run q M -> Nat.max a b<=run(plus p q)M.
Proof. cbn [run];lia. Qed.
Lemma succ_bound a p M: a<=run p M -> S a<=run(plus (constant 1)p)M.
Proof. cbn [run];lia. Qed.
Lemma pow_bound a e p M: a<=run p M -> a^e<=run(power p e)M.
Proof. rewrite power_run;apply Nat.pow_le_mono_l. Qed.
Lemma flat c M:c<=run(constant c)M.
Proof. reflexivity. Qed.

Lemma upper_size n: nodes(GroundBinderClosed.upper n)=
 2+nodes Order+1+nodes Codes.zero+n*S(nodes Codes.successor).
Proof.
 unfold GroundBinderClosed.upper,GroundBinderClosed.range_at,LeAt;cbn [nodes].
 rewrite !GroundDegreeTableSize.lift_size,GroundProofArguments.num_size,
  GroundDegreeTableSize.shift_size;change (nodes (@V0 0)) with 1;lia.
Qed.

(** At this point every input-dependent numerical operation is monotone.
    A maximum is paid by a sum; all source-only expressions are coefficients. *)
Local Ltac cover m n M :=
 lazymatch goal with |- ?a<=run ?p M =>
   first [lazymatch goal with H:a<=run ?q M |- _ => exact H end
         |lazymatch a with run ?q M => exact(Nat.le_refl (run q M)) end
         |tryif (lazymatch a with context[m]=>idtac |context[n]=>idtac |context[M]=>idtac end)
          then lazymatch a with
           |Nat.max _ _ => eapply max_bound;cover m n M
           |S _ => eapply succ_bound;cover m n M
           |_+_ => eapply add_bound;cover m n M
           |_*_ => eapply mul_bound;cover m n M
           |_^_ => eapply pow_bound;cover m n M
           |_ => idtac "unpriced:" a;fail 100
           end
          else exact(flat a M)] end.

Definition majorant {k}(p:formula(S k))(b:FirstOrder.term k)(P:poly):
 {Q:poly | forall M,GroundBinderWindow.W p b M (run P M)<=run Q M}.
Proof.
 eexists;intro M;unfold GroundBinderWindow.W.
 apply GroundBinderWindow.prefix_bound;intros m hm.
 apply GroundBinderWindow.prefix_bound;intros n hn.
 pose proof(@monotone(proj1_sig(GroundBinderAtomSize.magnitude b)) m M hm)as mag.
 rewrite (proj2_sig(GroundBinderAtomSize.magnitude b) m) in mag.
 pose proof(@monotone(proj1_sig(GroundBinderAtomSize.evaluation b)) m M hm)as evaluated.
 rewrite (proj2_sig(GroundBinderAtomSize.evaluation b) m) in evaluated.
 assert(cutoff:n<=run(proj1_sig(GroundBinderAtomSize.magnitude b))M)by exact(Nat.le_trans _ _ _ hn mag).
 change(m<=run input M) in hm.
 unfold GroundBinderWindow.both,GroundBinderWindow.all_at,GroundBinderWindow.pick_at,
   GroundBinderWindow.bytes,GroundBinderWindow.case_fee.
 rewrite !upper_size.
 cbv beta zeta delta [GroundBinderWindow.numeral_fee GroundBinderWindow.guard_fee
  GroundDegreeBoundedSize.budget GroundDegreeBoundedSizeBudget.height GroundDegreeBoundedSizeBudget.base
  GroundDegreeBoundedSizeBudget.motive_cap GroundDegreeBoundedSizeBudget.case_cap
  GroundDegreeBoundedSizeBudget.challenge_cap GroundDegreeBoundedSizeBudget.index_cap
  GroundDegreeBoundedSizeLeaves.products GroundDegreeBoundedSizeLeaves.sums
  GroundDegreeBoundedSizeLeaves.frame GroundDegreeBoundedSizeLeaves.observed GroundDegreeBoundedSizeLeaves.numerals
  GroundDegreeObservationSize.law_budget GroundDegreeObservationSize.enumeration
  GroundDegreeObservationSize.split_fee GroundDegreeObservationSize.allowance
  GroundDegreeObservationSize.base GroundDegreeTableSize.budget].
 cover m n M.
Defined.

Definition bill {k}(p:formula(S k))(b:FirstOrder.term k)(P:poly):poly:=proj1_sig(majorant p b P).
Theorem priced {k}(p:formula(S k))(b:FirstOrder.term k)(P:poly) M:
 GroundBinderWindow.W p b M (run P M)<=run(bill p b P) M.
Proof. apply (proj2_sig(majorant p b P)). Qed.
Print Assumptions priced.
