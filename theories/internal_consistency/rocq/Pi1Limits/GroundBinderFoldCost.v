(** Price the two paths of the actual finite scan without executing the scan
    to select the outer allowance. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRFirstOrder.
From Pi1Limits Require Import GroundBinderCost GroundBinderQuantifier GroundBinderDecision.
From Pi1Limits Require GroundBinderEvaluated GroundBinderEstimate GroundBinderPick GroundBinderValue
 GroundProofAtoms GroundProofMatrix.
Import FirstOrder.
Unset Implicit Arguments.

Definition allowance {n} (p:formula(S n)) (b:FirstOrder.term n)(W:nat->nat->nat):=
 (forall s v M hc,(forall j,v j<=M)->
  GroundBinderEvaluated.bill p s b v (largest n v) hc<=W M hc) /\
 (forall s v M hc i row, (forall j,v j<=M)->i<=GroundProofAtoms.value v b->nodes row<=hc->
  GroundBinderPick.node_bound p s b(GroundProofAtoms.value v b)(GroundProofAtoms.value v b+largest n v)
   (GroundBinderValue.witness v b)row<=W M hc) /\
 (forall M L L',L<=L'->W M L<=W M L').
Lemma range_max (f:nat->nat) N b:(forall i,i<=N->f i<=b)->maximum f N<=b.
Proof.
 intro small;unfold maximum.
 assert(bill:forall l,(forall x,In x l->x<=b)->fold_right Nat.max 0 l<=b).
 { induction l as[|a rest ih];intros paid;cbn [fold_right];[lia|apply Nat.max_lub;[apply paid;now left|apply ih;intros x h;apply paid;now right]]. }
 apply bill;intros x h;apply in_map_iff in h as[i[<- hi]];apply in_seq in hi;apply small;lia.
Qed.
Definition extend_price {n} (b:FirstOrder.term n) (W:nat->nat->nat) (F:nat->nat) M :=
 W M(F(M+GroundBinderEstimate.magnitude b M)).
Local Opaque GroundBinderEstimate.bound GroundBinderEvaluated.height GroundBinderPick.operator_bound
 GroundBinderPick.output GroundBinderLiteral.output GroundBinderValue.witness
 GroundBinderEvaluated.bill GroundBinderPick.node_bound GroundProofMatrix.scan
 GroundBinderDecision.maximum GroundBinderDecision.largest GroundProofAtoms.value GroundBinderEstimate.magnitude.

Theorem quantify {n} (p:formula(S n)) b (sub:program p) every F W
 (child_fee:affordable sub F)(fees:allowance p b W):
 affordable(GroundBinderQuantifier.run p b sub every)(extend_price b W F).
Proof.
 destruct sub as[c provider];intros v M fit;unfold extend_price.
 destruct fees as[all_fee [pick_fee mono]]. set(N:=GroundProofAtoms.value v b).
 pose proof(GroundBinderEstimate.magnitude_ok v b M fit)as high;fold N in high.
 set(child:=fun i=>provider(push v i)).
 set(L:=F(M+GroundBinderEstimate.magnitude b M)).
 assert(price:forall i,i<=N->nodes(GroundBinderDecision.term(child i))<=L).
 { intros i inside;unfold child,L;apply (child_fee(push v i)(M+GroundBinderEstimate.magnitude b M)).
   intro j;dependent elimination j as[fzero|fsucc j];[change(i<=M+GroundBinderEstimate.magnitude b M);lia|].
   change(v j<=M+GroundBinderEstimate.magnitude b M);pose proof(fit j);lia. }
 cbn [GroundBinderQuantifier.run projT2].
 match goal with |- context[GroundProofMatrix.scan ?test ?e ?upper] =>
   destruct(GroundProofMatrix.scan test e upper)as[everywhere|[i [inside off]]] end.
 - match goal with |- context[GroundBinderEvaluated.construct ?a ?s ?bb ?v ?m ?row ?c ?l ?room ?fits ?rows] =>
     destruct(GroundBinderEvaluated.construct a s bb v m row c l room fits rows)as[ty [size cap]] end.
   cbn [GroundBinderDecision.term]. eapply Nat.le_trans;[exact size|].
   eapply Nat.le_trans;[apply all_fee;exact fit|apply mono,range_max;exact price].
 - match goal with |- context[GroundBinderPick.construct ?a ?s ?bb ?v ?N ?i ?row ?eqp ?c ?m ?room ?inside ?nc ?fits ?ev ?eqcap ?picked ?rowcap] =>
     destruct(GroundBinderPick.construct a s bb v N i row eqp c m room inside nc fits ev eqcap picked rowcap)as[ty [size cap]] end.
   cbn [GroundBinderDecision.term]. eapply Nat.le_trans;[exact size|].
   apply(pick_fee _ _ _ _ i);[exact fit|exact inside|exact(price i inside)].
Qed.
Print Assumptions quantify.
