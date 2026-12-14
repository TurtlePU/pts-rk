(** Quantitative elimination of the literal membership telescope.
    The same applications, in the same order, receive both the typing and
    the rank bound. No conversion substitutes a normal proof for a branch. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRPositive
 DirectRFiniteTables DirectRFiniteObservations DirectRFiniteLawElimination DirectRLogic.
From Pi1Limits Require Import GroundDegree GroundDegreeContext GroundDegreeObservation.
Import ListNotations DirectRCommonCodes.CommonCodes Core Structural Positive FiniteTables FiniteObservations FiniteLawElimination.
Unset Implicit Arguments.

Lemma feed {n} (G:Ctx nat n) xs ks T f d :
 @wf nat RankSorts n G -> Typed G f (Arrows xs T) -> bounded G f d ->
 Forall2 (fun A k=>Typed G k A /\ inside G k d) xs ks ->
 Typed G (table_apply f ks) T /\ bounded G (table_apply f ks) d.
Proof.
 intros wfG;revert f. intro f; intros ty safe args;revert f ty safe.
 induction args as [|A k xs ks one rest ih];intros f ty safe;[now split|].
 destruct one as [tk sk]. pose proof (arrow_application _ _ _ _ _ ty tk) as w.
 apply ih;[exact w|eapply application;eassumption].
Qed.

Definition cost {n} (xs:list(Term nat n)):=fold_right (fun k a=>S(nodes k+a)) 0 xs.
Lemma spine_cost {n} (ks:list(Term nat n)) f : nodes(table_apply f ks)=nodes f+cost ks.
Proof. unfold table_apply;revert f;induction ks;intro f;cbn [fold_left cost fold_right];[lia|].
 rewrite IHks;unfold cost;cbn [nodes fold_right];lia. Qed.

Theorem instantiate {n} (G:Ctx nat n) A xs u h Q ks d :
 @wf nat RankSorts n G -> Typed G h (Membership A xs u) -> bounded G h d ->
 Typed G Q (Arrow A (𝓤 3)) -> inside G Q d ->
 Forall2 (fun x k=>Typed G k (app Q x) /\ inside G k d) xs ks ->
 let t:=table_apply (app h Q) ks in
 Typed G t (app Q u) /\ bounded G t d /\ nodes t=S(nodes h+nodes Q)+cost ks.
Proof.
 intros wfG wh sh wQ sQ rows t.
 pose proof (tApp wh wQ) as w.
 change (Typed G (app h Q) (subst (Arrows (map (fun x=>app V0(shift x)) xs)
   (app V0(shift u))) Q)) in w.
 unfold subst in w;rewrite replace_arrows,map_map in w.
 assert (sub : forall x : Term nat n, subst (app V0(shift x)) Q=app Q x).
 { intro x;rewrite subst_app,subst_V0,substitute_shift;reflexivity. }
 change (Typed G (app h Q) (Arrows (map (fun x=>subst (app V0(shift x)) Q) xs)
   (subst (app V0(shift u)) Q))) in w.
 rewrite sub,(map_ext _ _ sub) in w.
 assert (args : Forall2 (fun A k=>Typed G k A /\ inside G k d) (map (app Q)xs) ks).
 { clear -rows. induction rows;constructor;auto. }
 destruct (feed _ _ _ _ _ d wfG w (application _ _ _ _ d wfG w sh sQ) args) as [wt bill].
 split;[exact wt|split;[exact bill|exact (spine_cost ks (app h Q))]].
Qed.

Lemma scoped_spine {n} (env:nat->Term nat n) xs f :
 scoped env (spine xs f)=table_apply(scoped env f)(map(scoped env)xs).
Proof. revert f;induction xs;intro f;[reflexivity|apply IHxs]. Qed.

Definition padded_spine {n} h Q ks (id:Term nat n) := app(table_apply(app h Q)ks)id.
Theorem unpad {n} (G:Ctx nat n) xs u h Q ks id T d :
 @wf nat RankSorts n G -> Typed G h (delta xs u) -> bounded G h d ->
 Typed G Q (Arrow (selector_type xs)(𝓤 3)) -> inside G Q d ->
 Forall2 (fun x k=>Typed G k (app Q x) /\ inside G k d) (points xs) ks ->
 Typed G (Arrow (lift_closed J2) T)(𝓤 3) -> app Q u =ᵝ Arrow (lift_closed J2) T ->
 Typed G id (lift_closed J2) -> inside G id d ->
 let t:=padded_spine h Q ks id in
 Typed G t T /\ bounded G t d /\ nodes t=2+nodes h+nodes Q+cost ks+nodes id.
Proof.
 intros wfG wh sh wQ sQ args formed conv wi si t.
 destruct (instantiate G (selector_type xs) (points xs) u h Q ks d wfG wh sh wQ sQ args) as [w [s len]].
 pose proof(arrow_application _ _ _ _ _ (tConv w formed conv) wi) as wt.
 split;[exact wt|split;[eapply application; eassumption|unfold t,padded_spine;cbn [nodes];lia]].
Qed.
Print Assumptions instantiate.
Print Assumptions unpad.
