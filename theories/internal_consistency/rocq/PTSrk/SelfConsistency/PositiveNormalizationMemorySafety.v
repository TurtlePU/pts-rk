(** Rank descent of the actual non-erasing memory pass. Original RankSafe
    handles the erased term; GarbageSafe handles every retained payload in
    its actual original typing context. No normalization theorem is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation Reduction DefEq.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks Morphisms Safety Descent.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory PositiveNormalizationMemoryTyping.

Module PositiveNormalizationMemorySafety.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
 PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping.

Lemma pass_erasure_safe n G(t:memory n)T d:
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->
 RankSafe G(erase t)(S d) ->RankSafe G(erase(memory_pass t))d.
Proof. intros;rewrite erase_pass;eapply greedy_safe_descent;eassumption. Qed.
Lemma pass_erasure_typed n G(t:memory n)T:
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->
 @typ nat RankSorts n G(erase(memory_pass t))T.
Proof. intros;rewrite erase_pass;eapply subject_reduction';eauto using greedy_sound. Qed.

Lemma apply_garbage_safe n(f:memory n):forall G A B u d,
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase f)(Π A B) ->
 @typ nat RankSorts n G(erase u)A ->MemorySafe G f d ->MemorySafe G u d ->
 (isLambda(erase f)=true ->forall q,TypeRank G(erase u)q ->q<=d) ->
 GarbageSafe G(memory_apply f u)d.
Proof.
 induction f;intros G A B u d HG HF HU[RSF GSF][RSU GSU]HR;
 cbn[memory_apply GarbageSafe erase]in *;
 try(solve[split;assumption]).
 - destruct RSF as[RSA RSB];destruct GSF as[GSA GSB].
   destruct(λ_inversion RankSorts(erase f1)(Π A B)(erase f2)HF)
    as[a[T[HA[HB HE]]]].
   apply equiv_Π_inversion in HE as[HEA HEB].
   assert(HUA:@typ nat RankSorts n G(erase u)(erase f1)).
   { eapply typ_conv;[exact HU|exact HA|exact HEA]. }
   destruct(typing_type_rank G(erase u)A HG HU)as[q HQ].
   assert(HQD:q<=d)by(apply HR;[reflexivity|exact HQ]).
   pose proof(memory_safe_substitution n G u(erase f1)f2 T d q HG
    ltac:(eapply wf_cons;eassumption)HUA HB HQ(conj RSU GSU)(conj RSB GSB))as HSub.
   replace(Nat.max d q)with d in HSub by lia;destruct HSub as[_ GSub].
   split.
   + split.
     * split;[exact GSub|];split;[exact GSA|];exists(𝓤 a);split;assumption.
     * split;[exact GSU|];exists A;split;assumption.
   + split;[exact I|];exists(𝓤 0);split;[constructor;reflexivity|exact I].
 - destruct GSF as[GSF[GG HGg]];split;[|split;assumption].
   eapply IHf1;[exact HG|exact HF|exact HU|split;eassumption|split;eassumption|exact HR].
Qed.

Theorem pass_garbage_safe n(t:memory n):forall G T d,
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->
 MemorySafe G t(S d) ->GarbageSafe G(memory_pass t)d.
Proof.
 induction t;intros G T d HG HT[RS GS];cbn[memory_pass GarbageSafe erase]in *;try exact I.
 - destruct(Π_inversion RankSorts(erase t1)T(erase t2)HT)
    as[a[b[r[Hrule[HA[HB HE]]]]]];destruct RS as[RSA RSB];destruct GS as[GSA GSB].
   assert(HGA:@wf nat RankSorts(S n)(G & erase t1))by(eapply wf_cons;eassumption).
   split;[eapply IHt1;[exact HG|exact HA|split;eassumption]|].
   rewrite erase_pass;eapply garbage_context_last;[exact HG|exact HA|apply greedy_sound| |].
   + eapply pass_erasure_typed;[exact HGA|exact HB].
   + eapply IHt2;[exact HGA|exact HB|split;eassumption].
 - destruct(λ_inversion RankSorts(erase t1)T(erase t2)HT)
    as[a[B[HA[HB HE]]]];destruct RS as[RSA RSB];destruct GS as[GSA GSB].
   assert(HGA:@wf nat RankSorts(S n)(G & erase t1))by(eapply wf_cons;eassumption).
   split;[eapply IHt1;[exact HG|exact HA|split;eassumption]|].
   rewrite erase_pass;eapply garbage_context_last;[exact HG|exact HA|apply greedy_sound| |].
   + eapply pass_erasure_typed;[exact HGA|exact HB].
   + eapply IHt2;[exact HGA|exact HB|split;eassumption].
 - destruct(app_inversion RankSorts(erase t1)(erase t2)T HT)as[A[B[HF[HU HE]]]].
   assert(HBound:RedexBound G(app(erase t1)(erase t2))(S d))by(apply safe_to_bound;exact RS).
   destruct RS as[RSF[RSU RSH]];destruct GS as[GSF GSU].
   assert(HF':@typ nat RankSorts n G(erase(memory_pass t1))(Π A B))by(apply pass_erasure_typed;assumption).
   assert(HU':@typ nat RankSorts n G(erase(memory_pass t2))A)by(apply pass_erasure_typed;assumption).
   eapply apply_garbage_safe;[exact HG|exact HF'|exact HU'| | |].
   + split;[eapply pass_erasure_safe;eassumption|eapply IHt1;[exact HG|exact HF|split;eassumption]].
   + split;[eapply pass_erasure_safe;eassumption|eapply IHt2;[exact HG|exact HU|split;eassumption]].
   + intros HL q HQ;destruct(type_is_correct _ _ HF HG)as[r HProd].
     assert(HFR:TypeRank G(erase(memory_pass t1))r)by(exists(Π A B);split;assumption).
     assert(HR:r<=S d).
     { rewrite erase_pass in HL,HFR.
       eapply greedy_contracted_head_bound;[exact HG|exact HT|exact HBound|exact HL|exact HFR]. }
     destruct(application_argument_rank G(erase(memory_pass t1))(erase(memory_pass t2))A B r HG HF' HU' HFR)
      as[q'[HQ' HLess]].
     assert(E:q=q')by(eapply type_rank_unique;eassumption);lia.
 - destruct GS as[GST[GSG[U[HU RSU]]]];split.
   + eapply IHt1;[exact HG|exact HT|split;eassumption].
   + split;[eapply IHt2;[exact HG|exact HU|split;eassumption]|].
     exists U;split;[apply pass_erasure_typed;assumption|eapply pass_erasure_safe;eassumption].
Qed.

Theorem memory_pass_safe n G(t:memory n)T d:
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->
 MemorySafe G t(S d) ->MemorySafe G(memory_pass t)d.
Proof.
 intros HG HT[RS GS];split;[eapply pass_erasure_safe;eassumption|].
 eapply pass_garbage_safe;[exact HG|exact HT|split;eassumption].
Qed.

Lemma normal_greedy n(t:Term nat n):normalb t=true ->greedy t=t.
Proof.
 induction t;cbn[normalb greedy];intro H;try reflexivity.
 - apply andb_true_iff in H as[HA HB];rewrite(IHt1 HA),(IHt2 HB);reflexivity.
 - apply andb_true_iff in H as[HA HB];rewrite(IHt1 HA),(IHt2 HB);reflexivity.
 - repeat rewrite andb_true_iff in H;destruct H as[[HF HU]HL].
   rewrite(IHt1 HF),(IHt2 HU);destruct t1;try reflexivity;discriminate.
Qed.

Lemma apply_memory_normal n(f:memory n):forall u,
 memory_normal f=true ->memory_normal u=true ->isLambda(erase f)=false ->
 memory_normal(memory_apply f u)=true.
Proof.
 induction f;intros u HF HU HL;cbn[memory_apply memory_normal memory_head_plain erase]in *.
 - rewrite HU;reflexivity.
 - rewrite HF,HU;reflexivity.
 - rewrite HU;reflexivity.
 - discriminate.
 - rewrite HF,HU;reflexivity.
 - apply andb_true_iff in HF as[HF HG];rewrite(IHf1 u HF HU HL),HG;reflexivity.
Qed.

Theorem zero_safe_cleanup n(t:memory n):forall G T,
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->
 MemorySafe G t 0 ->memory_normal(memory_pass t)=true.
Proof.
 induction t;intros G T HG HT[RS GS];cbn[memory_pass erase GarbageSafe]in *;try reflexivity.
 - destruct(Π_inversion RankSorts(erase t1)T(erase t2)HT)
    as[a[b[r[Hrule[HA[HB HE]]]]]];destruct RS as[RSA RSB];destruct GS as[GSA GSB].
   cbn[memory_normal];apply andb_true_iff;split.
   + eapply IHt1;[exact HG|exact HA|split;eassumption].
   + eapply IHt2;[eapply wf_cons;eassumption|exact HB|split;eassumption].
 - destruct(λ_inversion RankSorts(erase t1)T(erase t2)HT)
    as[a[B[HA[HB HE]]]];destruct RS as[RSA RSB];destruct GS as[GSA GSB].
   cbn[memory_normal];apply andb_true_iff;split.
   + eapply IHt1;[exact HG|exact HA|split;eassumption].
   + eapply IHt2;[eapply wf_cons;eassumption|exact HB|split;eassumption].
 - assert(HNormal:normalb(app(erase t1)(erase t2))=true).
   { eapply zero_bound_normal;[exact HG|exact HT|apply safe_to_bound;exact RS]. }
   cbn[normalb]in HNormal;repeat rewrite andb_true_iff in HNormal.
   destruct HNormal as[[HNF HNU]HNL];apply negb_true_iff in HNL.
   destruct(app_inversion RankSorts(erase t1)(erase t2)T HT)as[A[B[HF[HU HE]]]].
   destruct RS as[RSF[RSU RSH]];destruct GS as[GSF GSU].
   apply apply_memory_normal.
   + eapply IHt1;[exact HG|exact HF|split;eassumption].
   + eapply IHt2;[exact HG|exact HU|split;eassumption].
   + rewrite erase_pass,(normal_greedy _ _ HNF);exact HNL.
 - destruct GS as[GST[GSG[U[HU RSU]]]];cbn[memory_normal];apply andb_true_iff;split.
   + eapply IHt1;[exact HG|exact HT|split;eassumption].
   + eapply IHt2;[exact HG|exact HU|split;eassumption].
Qed.

End PositiveNormalizationMemorySafety.
Print Assumptions PositiveNormalizationMemorySafety.memory_pass_safe.
Print Assumptions PositiveNormalizationMemorySafety.zero_safe_cleanup.
