(** Price the same program that selects the truth value and original proof.
    Bounds are uniform in the valuation below the numeric input ceiling. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRFirstOrder.
From Pi1Limits Require Import GroundBinderDecision GroundBinderProposition GroundBinderMatrix
 GroundProofArguments GroundProofSequent.
Import FirstOrder.
Unset Implicit Arguments.

Definition affordable {n p}(prog:@GroundBinderDecision.program n p)(price:nat->nat):=
 forall v M,(forall i,v i<=M)->nodes(GroundBinderDecision.term(projT2 prog v))<=price M.
Definition joins {n} imp (p q:formula n) (L R:nat->nat) M :=
 four(fun a b=>nodes(GroundBinderProposition.op imp a b p q))+
 n*(3*coefficient*(S M)^2+2)+L M+R M+2.
Lemma bottom n:affordable(GroundBinderDecision.bottom n)(fun _=>nodes(lam DirectRCodes.Codes.Bottom (@DirectRCodes.Codes.V0 0))).
Proof. intros v M small;apply Nat.le_refl. Qed.

Theorem compound {n} (p q:formula n) l r imp L R (left:affordable l L)(right:affordable r R):
 affordable(GroundBinderDecision.compound p q l r imp)(joins imp p q L R).
Proof.
 destruct l as[cl fn],r as[cr arg];intros v M fit;specialize(left v M fit);specialize(right v M fit).
 cbn [GroundBinderDecision.compound projT2] in *.
 destruct (GroundBinderProposition.construct _ _ _ _ _ _ _ _ _ _ _ _) as[ty fee].
 cbn [GroundBinderDecision.term];unfold GroundBinderProposition.term,joins.
 set(a:=GroundBinderDecision.bit(fn v));set(b:=GroundBinderDecision.bit(arg v)).
 pose proof(run_size(GroundBinderProposition.op imp a b p q)n v M fit) as sz.
 pose proof(below(fun a b=>nodes(GroundBinderProposition.op imp a b p q))a b)as z;cbv beta in z.
 cbn [nodes]. match goal with |- S(S(?x+?y)+?u)<=_ => replace(S(S(x+y)+u))with(x+y+u+2)by lia end.
 apply Nat.add_le_mono_r,Nat.add_le_mono;[|exact right].
 apply Nat.add_le_mono;[|exact left]. eapply Nat.le_trans;[exact sz|apply Nat.add_le_mono_r;exact z].
Qed.
Print Assumptions compound.
