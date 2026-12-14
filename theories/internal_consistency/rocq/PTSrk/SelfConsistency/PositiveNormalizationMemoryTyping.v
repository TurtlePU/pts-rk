(** Original typing and rank guards for retained garbage. This is a predicate
    on an external memory device, not a replacement typing system. Every
    payload is typed by the unchanged original PTS in its actual binder context. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
 PositiveNormalizationMemorySubstitution.

Module PositiveNormalizationMemoryTyping.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
 PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution.

Fixpoint GarbageSafe {n}(G:Ctx nat n)(t:memory n)d:Prop :=
 match t with
 | MSort _|MVar _=>True
 | MPi A B|MLam A B=>GarbageSafe G A d /\ GarbageSafe(G & erase A)B d
 | MApp f u=>GarbageSafe G f d /\ GarbageSafe G u d
 | Keep t g=>GarbageSafe G t d /\ GarbageSafe G g d /\
   exists U,@typ nat RankSorts n G(erase g)U /\ RankSafe G(erase g)d
 end.
Definition MemorySafe {n}(G:Ctx nat n)(t:memory n)d :=
 RankSafe G(erase t)d /\ GarbageSafe G t d.

Lemma garbage_embed n(t:Term nat n):forall G d,GarbageSafe G(embed t)d.
Proof.
 induction t;intros;cbn[embed GarbageSafe];try exact I;
 rewrite ?erase_embed;split;auto.
Qed.
Lemma memory_safe_embed n G(t:Term nat n)d:
 RankSafe G t d ->MemorySafe G(embed t)d.
Proof. intro H;split;[now rewrite erase_embed|apply garbage_embed]. Qed.

Lemma garbage_monotone n(t:memory n):forall G a b,
 GarbageSafe G t a ->a<=b ->GarbageSafe G t b.
Proof.
 induction t;intros G a b H Hab;cbn[GarbageSafe]in *;try exact I;
 try(solve[destruct H;split;eauto]).
 destruct H as[Ht[Hg[U[HU HS]]]];split;[eauto|];split;[eauto|].
 exists U;split;[exact HU|eapply safe_monotone;eassumption].
Qed.
Lemma memory_safe_monotone n(t:memory n)G a b:
 MemorySafe G t a ->a<=b ->MemorySafe G t b.
Proof. intros[H Gt]Hab;split;[eapply safe_monotone|eapply garbage_monotone];eassumption. Qed.

Theorem garbage_rename m(t:memory m):forall G T n D(rho:Fin m->Fin n)d,
 @wf nat RankSorts m G ->@wf nat RankSorts n D ->
 @typ nat RankSorts m G(erase t)T ->TypedRen G D rho ->
 GarbageSafe G t d ->GarbageSafe D(memory_rename rho t)d.
Proof.
 induction t;intros G T k D rho d HG HD HT HR HS;
 cbn[erase memory_rename GarbageSafe]in *;try exact I;
 rewrite ?erase_rename.
 - destruct(Π_inversion RankSorts(erase t1)T(erase t2)HT)
   as[a[b[r[Hrule[HA[HB HE]]]]]];destruct HS as[HSa HSb];split.
   + eapply IHt1;eassumption.
   + eapply IHt2;[eapply wf_cons;eassumption| |exact HB|apply typed_ren_lift;exact HR|exact HSb].
     eapply wf_cons with(ℓ:=a);[exact HD|].
     change(typ D(rename rho(erase t1))(rename rho(𝓤 a)));eapply typing_rename;eassumption.
 - destruct(λ_inversion RankSorts(erase t1)T(erase t2)HT)
   as[a[B[HA[HB HE]]]];destruct HS as[HSa HSb];split.
   + eapply IHt1;eassumption.
   + eapply IHt2;[eapply wf_cons;eassumption| |exact HB|apply typed_ren_lift;exact HR|exact HSb].
     eapply wf_cons with(ℓ:=a);[exact HD|].
     change(typ D(rename rho(erase t1))(rename rho(𝓤 a)));eapply typing_rename;eassumption.
 - destruct(app_inversion RankSorts(erase t1)(erase t2)T HT)as[A[B[HF[HU HE]]]].
   destruct HS;split;[eapply IHt1|eapply IHt2];eassumption.
 - destruct HS as[HS1[HS2[U[HU HSU]]]];split;[eapply IHt1;eassumption|].
   split;[eapply IHt2;eassumption|].
   exists(rename rho U);split;[eapply typing_rename|eapply safe_rename];eassumption.
Qed.

Lemma garbage_shift n G(t:memory n)T A d a:
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->
 @typ nat RankSorts n G A(𝓤 a) ->GarbageSafe G t d ->
 GarbageSafe(G & A)(memory_shift t)d.
Proof.
 intros;unfold memory_shift;eapply garbage_rename;eauto using typed_ren_shift.
 eapply wf_cons;eassumption.
Qed.

Lemma typed_memory_lift m n G D(sigma:Fin m->memory n)A:
 TypedSub G D(fun i=>erase(sigma i)) ->
 TypedSub(G & A)(D & replace(fun i=>erase(sigma i))A)
  (fun i=>erase(memory_transpose sigma i)).
Proof.
 intros HS i;unfold TypedSub in *;rewrite erase_transpose.
 rewrite(replace_ext _ _ (erase_transpose m n sigma)).
 apply typed_sub_lift;exact HS.
Qed.
Lemma safe_memory_lift m n G D(sigma:Fin m->memory n)A d a:
 @wf nat RankSorts n D ->TypedSub G D(fun i=>erase(sigma i)) ->
 @typ nat RankSorts n D(replace(fun i=>erase(sigma i))A)(𝓤 a) ->
 SafeImages D(fun i=>erase(sigma i))d ->
 SafeImages(D & replace(fun i=>erase(sigma i))A)
  (fun i=>erase(memory_transpose sigma i))d.
Proof.
 intros HD HS HA HI i;rewrite erase_transpose.
 eapply safe_images_lift;eassumption.
Qed.
Lemma garbage_images_lift m n G D(sigma:Fin m->memory n)A d a:
 @wf nat RankSorts n D ->TypedSub G D(fun i=>erase(sigma i)) ->
 @typ nat RankSorts n D(replace(fun i=>erase(sigma i))A)(𝓤 a) ->
 (forall i,GarbageSafe D(sigma i)d) ->
 forall i,GarbageSafe(D & replace(fun i=>erase(sigma i))A)(memory_transpose sigma i)d.
Proof.
 intros HD HS HA HI i;dependent elimination i;cbn[memory_transpose fin_match GarbageSafe];[exact I|].
 eapply garbage_shift;[exact HD|apply HS|exact HA|apply HI].
Qed.

Theorem garbage_replace m(t:memory m):forall G T n D(sigma:Fin m->memory n)d,
 @wf nat RankSorts m G ->@wf nat RankSorts n D ->
 @typ nat RankSorts m G(erase t)T ->TypedSub G D(fun i=>erase(sigma i)) ->
 SafeImages D(fun i=>erase(sigma i))d ->
 (forall i,GarbageSafe D(sigma i)d) ->GarbageSafe G t d ->
 GarbageSafe D(memory_replace sigma t)d.
Proof.
 induction t;intros G T k D sigma d HG HD HT HS HI HGI HGt;
 cbn[erase memory_replace GarbageSafe]in *;try exact I;
 rewrite ?erase_replace.
 - destruct(Π_inversion RankSorts(erase t1)T(erase t2)HT)
   as[a[b[r[Hrule[HA[HB HE]]]]]];destruct HGt as[HGa HGb].
   assert(HAs:@typ nat RankSorts k D(replace(fun i=>erase(sigma i))(erase t1))(𝓤 a)).
   { change(typ D(replace(fun i=>erase(sigma i))(erase t1))(replace(fun i=>erase(sigma i))(𝓤 a))).
     eapply typing_replace;eassumption. }
   split;[eapply IHt1;eassumption|].
   eapply IHt2;[eapply wf_cons;eassumption|eapply wf_cons;eassumption|exact HB|
    apply typed_memory_lift;exact HS|eapply safe_memory_lift;eassumption|
    eapply garbage_images_lift;eassumption|exact HGb].
 - apply HGI.
 - destruct(λ_inversion RankSorts(erase t1)T(erase t2)HT)
   as[a[B[HA[HB HE]]]];destruct HGt as[HGa HGb].
   assert(HAs:@typ nat RankSorts k D(replace(fun i=>erase(sigma i))(erase t1))(𝓤 a)).
   { change(typ D(replace(fun i=>erase(sigma i))(erase t1))(replace(fun i=>erase(sigma i))(𝓤 a))).
     eapply typing_replace;eassumption. }
   split;[eapply IHt1;eassumption|].
   eapply IHt2;[eapply wf_cons;eassumption|eapply wf_cons;eassumption|exact HB|
    apply typed_memory_lift;exact HS|eapply safe_memory_lift;eassumption|
    eapply garbage_images_lift;eassumption|exact HGb].
 - destruct(app_inversion RankSorts(erase t1)(erase t2)T HT)as[A[B[HF[HU HE]]]].
   destruct HGt;split;[eapply IHt1|eapply IHt2];eassumption.
 - destruct HGt as[HG1[HG2[U[HU HR]]]];split;[eapply IHt1;eassumption|].
   split;[eapply IHt2;eassumption|].
   exists(replace(fun i=>erase(sigma i))U);split;[eapply typing_replace|eapply safe_replace];eassumption.
Qed.

Theorem memory_safe_replace m(t:memory m)G T n D(sigma:Fin m->memory n)d:
 @wf nat RankSorts m G ->@wf nat RankSorts n D ->
 @typ nat RankSorts m G(erase t)T ->TypedSub G D(fun i=>erase(sigma i)) ->
 SafeImages D(fun i=>erase(sigma i))d ->
 (forall i,GarbageSafe D(sigma i)d) ->MemorySafe G t d ->
 MemorySafe D(memory_replace sigma t)d.
Proof.
 intros HG HD HT HS HI HGI[HR HGS];split.
 - rewrite erase_replace;eapply safe_replace;eassumption.
 - eapply garbage_replace;eassumption.
Qed.

Theorem garbage_context_last n G A A'(t:memory(S n))T d a:
 @wf nat RankSorts n G ->@typ nat RankSorts n G A(𝓤 a) ->
 reduces_to nat n A A' ->@typ nat RankSorts(S n)(G & A)(erase t)T ->
 GarbageSafe(G & A)t d ->GarbageSafe(G & A')t d.
Proof.
 intros HG HA HR HT HS;rewrite <-(memory_rename_id t).
 eapply garbage_rename;[eapply wf_cons;eassumption| |exact HT| |exact HS].
 - eapply wf_cons with(ℓ:=a);[exact HG|];eapply subject_reduction';eassumption.
 - eapply typed_ren_context_last;eassumption.
Qed.

Theorem memory_safe_substitution n G(u:memory n)U(t:memory(S n))T d a:
 @wf nat RankSorts n G ->@wf nat RankSorts(S n)(G & U) ->
 @typ nat RankSorts n G(erase u)U ->@typ nat RankSorts(S n)(G & U)(erase t)T ->
 TypeRank G(erase u)a ->MemorySafe G u d ->MemorySafe(G & U)t d ->
 MemorySafe G(memory_subst t u)(Nat.max d a).
Proof.
 intros HG HGU HU HT HR[HSu HGu][HSt HGt];unfold memory_subst.
 eapply memory_safe_replace;[exact HGU|exact HG|exact HT| | | |].
 - intro i;dependent elimination i;cbn[fin_match erase index ctx_top ctx_pred].
   + unfold shift;rewrite replace_rename;cbn;rewrite replace_var;exact HU.
   + unfold shift;rewrite replace_rename;cbn;rewrite replace_var;constructor.
 - intros i;dependent elimination i;cbn[fin_match erase].
   + split;[eapply safe_monotone;[exact HSu|apply Nat.le_max_l]|].
     intros Hl r Hr;assert(E:a=r)by(exact(type_rank_unique G(erase u)a r HG HR Hr));subst;apply Nat.le_max_r.
   + split;[exact I|discriminate].
 - intros i;dependent elimination i;cbn[fin_match GarbageSafe];[|exact I].
   eapply garbage_monotone;[exact HGu|apply Nat.le_max_l].
 - eapply memory_safe_monotone;[split;eassumption|apply Nat.le_max_l].
Qed.

End PositiveNormalizationMemoryTyping.
Print Assumptions PositiveNormalizationMemoryTyping.garbage_rename.
Print Assumptions PositiveNormalizationMemoryTyping.garbage_replace.
Print Assumptions PositiveNormalizationMemoryTyping.memory_safe_substitution.
