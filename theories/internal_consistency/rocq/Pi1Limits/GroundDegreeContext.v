From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From Pi1Limits Require Import GroundDegree.
Import Core Structural CommonCodes.
Unset Implicit Arguments.

Lemma relax {n} (t:Term nat n) : forall G c d, c<=d -> inside G t c -> inside G t d.
Proof.
 induction t; cbn [inside]; intros G c d le H; try exact I;
   destruct H as [here [left right]]. all: split;
   [intros r hr; eapply Nat.le_trans; [eapply here; exact hr|exact le]|
    split; eauto].
Qed.

Lemma move_ranks {n m} G D (f:Fin n->Fin m) t T c :
 @wf nat RankSorts n G -> @wf nat RankSorts m D -> TypedRen G D f ->
 Typed G t T -> ranks G t c -> ranks D (rename f t) c.
Proof.
 intros old new move tT cap r hr. destruct (typing_type_rank G t T old tT) as [s hs].
 replace r with s; [exact (cap s hs)|].
 exact (type_rank_unique D _ _ _ new (type_rank_rename G D f t s move hs) hr).
Qed.

Lemma move_inside {n} (t:Term nat n) : forall m G D (f:Fin n->Fin m) T c,
 @wf nat RankSorts n G -> @wf nat RankSorts m D -> TypedRen G D f ->
 Typed G t T -> inside G t c -> inside D (rename f t) c.
Proof.
 induction t as [n i|n A left B right|n i|n A left b right|n f left u right];
   intros m G D ren T c old new move typed H; cbn [rename inside] in *; try exact I;
   destruct H as [head [l r]].
 - destruct (Π_inversion RankSorts _ _ _ typed) as (a & b & q & rule & dom & cod & eq).
   pose proof (tPi dom cod) as principal.
   split.
   + intros s sort. replace s with (Nat.max (S a) b); [apply head,principal|].
     exact (sort_rank_unique D _ _ _ (typing_rename G D ren _ _ move principal) sort).
   + split; [eapply left; eassumption|].
     eapply right with (G:=G & A); [exact (wf_cons _ old dom)|eapply wf_cons; [exact new|
       exact (typing_rename G D ren _ _ move dom)]|eapply typed_ren_lift; exact move|
       exact cod|exact r].
 - destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   split; [exact (move_ranks G D ren _ _ c old new move typed head)|].
   split; [eapply left; eassumption|].
   eapply right with (G:=G & A); [exact (wf_cons _ old dom)|eapply wf_cons; [exact new|
     exact (typing_rename G D ren _ _ move dom)]|eapply typed_ren_lift; exact move|
     exact body|exact r].
 - destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
   split; [exact (move_ranks G D ren _ _ c old new move fn head)|].
   split; [eapply left|eapply right]; eassumption.
Qed.

Lemma lifted {n} (G:Ctx nat n) t T c : @wf nat RankSorts n G ->
 Typed ε t T -> inside ε t c -> inside G (lift_closed t) c.
Proof.
 intros wfG typ safe. eapply move_inside; [constructor|exact wfG|
   intros i; inversion i|exact typ|exact safe].
Qed.

Lemma application {n} (G:Ctx nat n) f u T c : @wf nat RankSorts n G ->
 Typed G (app f u) T -> bounded G f c -> inside G u c -> bounded G (app f u) c.
Proof.
 intros wfG typed [head fs] us. split; [|exact (conj head (conj fs us))].
 destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
 destruct (typing_type_rank _ _ _ wfG fn) as [r rr].
 intros q qr; eapply Nat.le_trans; [eapply application_rank_le_function; eassumption|exact (head r rr)].
Qed.
Print Assumptions move_inside.
