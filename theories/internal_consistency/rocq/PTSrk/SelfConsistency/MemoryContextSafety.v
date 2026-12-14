(** Declaration completion preserves the ORIGINAL native rank allowance.
    Environment entries are actual typed declaration memories, not arbitrary
    lookup tables or semantic realizability assumptions. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping MemoryContextCompletion.

Module MemoryContextSafety.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  MemoryContextCompletion.MemoryContextCompletion.

Definition declaration_environment {n} (G : Ctx nat n) (H : Fin n -> memory n) R :=
  forall i,erase (H i)=G !! i /\ MemorySafe G (H i) R /\
    exists a,@typ nat RankSorts n G (erase (H i)) (𝓤 a).

Lemma shifted_safe n G (t : memory n) T A a R :
  @wf nat RankSorts n G -> @typ nat RankSorts n G (erase t) T ->
  @typ nat RankSorts n G A (𝓤 a) -> MemorySafe G t R ->
  MemorySafe (G & A) (memory_shift t) R.
Proof.
  intros WG PT PA [ST GT];split.
  - unfold memory_shift;rewrite erase_rename;eapply safe_shift;eassumption.
  - eapply garbage_shift;eassumption.
Qed.

Lemma extended_environment n G H (A : memory n) a R :
  @wf nat RankSorts n G -> @typ nat RankSorts n G (erase A) (𝓤 a) ->
  MemorySafe G A R -> declaration_environment G H R ->
  declaration_environment (G & erase A) (extend H A) R.
Proof.
  intros WG PA SA HE i;dependent elimination i as [fzero|fsucc i];cbn [extend fin_match].
  - split;[unfold memory_shift;rewrite erase_rename;reflexivity|].
    split;[eapply shifted_safe;eassumption|].
    exists a;unfold memory_shift;rewrite erase_rename.
    change (typ (G & erase A) (rename fsucc (erase A)) (rename fsucc (𝓤 a))).
    eapply typing_rename;[apply typed_ren_shift|exact PA].
  - destruct (HE i) as [EI [SI [b PI]]];split.
    + change (erase (memory_shift (H i))=shift (G !! i)).
      unfold memory_shift;rewrite erase_rename,EI;reflexivity.
    + split;[eapply shifted_safe;eassumption|].
      exists b;unfold memory_shift;rewrite erase_rename.
      change (typ (G & erase A) (rename fsucc (erase (H i))) (rename fsucc (𝓤 b))).
      eapply typing_rename;[apply typed_ren_shift|exact PI].
Qed.

Theorem safe n (t : memory n) : forall G T H R,
  @wf nat RankSorts n G -> @typ nat RankSorts n G (erase t) T ->
  declaration_environment G H R -> MemorySafe G t R ->
  MemorySafe G (complete t H) R.
Proof.
  induction t;intros G T H R WG PT HE [ST GT];split;
    try solve [rewrite erasure;exact ST].
  all: cbn [complete GarbageSafe] in *.
  - exact I.
  - destruct (Π_inversion RankSorts (erase t1) T (erase t2) PT)
      as [a [b [r [HR [PA [PB EQ]]]]]].
    destruct ST as [SA SB],GT as [GA GB].
    pose proof (IHt1 G _ H R WG PA HE (conj SA GA)) as IA.
    assert (EA : @typ nat RankSorts n G (erase (complete t1 H)) (𝓤 a)).
    { rewrite erasure;exact PA. }
    pose proof (extended_environment _ _ _ _ _ _ WG EA IA HE) as EH.
    rewrite erasure in EH;rewrite erasure;split;[exact (proj2 IA)|].
    exact (proj2 (IHt2 (G & erase t1) _ (extend H (complete t1 H)) R
      (wf_cons a WG PA) PB EH (conj SB GB))).
  - destruct (HE f) as [EI [[SI GI] [a PI]]].
    split;[exact I|];split;[exact GI|exists (𝓤 a);auto].
  - destruct (λ_inversion RankSorts (erase t1) T (erase t2) PT)
      as [a [B [PA [PB EQ]]]].
    destruct ST as [SA SB],GT as [GA GB].
    pose proof (IHt1 G _ H R WG PA HE (conj SA GA)) as IA.
    assert (EA : @typ nat RankSorts n G (erase (complete t1 H)) (𝓤 a)).
    { rewrite erasure;exact PA. }
    pose proof (extended_environment _ _ _ _ _ _ WG EA IA HE) as EH.
    rewrite erasure in EH;rewrite erasure;split;[exact (proj2 IA)|].
    exact (proj2 (IHt2 (G & erase t1) _ (extend H (complete t1 H)) R
      (wf_cons a WG PA) PB EH (conj SB GB))).
  - destruct (app_inversion RankSorts (erase t1) (erase t2) T PT)
      as [A [B [PF [PU EQ]]]].
    destruct ST as [SF [SU SH]],GT as [GF GU];split.
    + exact (proj2 (IHt1 G _ H R WG PF HE (conj SF GF))).
    + exact (proj2 (IHt2 G _ H R WG PU HE (conj SU GU))).
  - destruct GT as [Gt [Gg [U [PU SU]]]];split.
    + exact (proj2 (IHt1 G _ H R WG PT HE (conj ST Gt))).
    + split;[exact (proj2 (IHt2 G _ H R WG PU HE (conj SU Gg)))|].
      rewrite erasure;exists U;auto.
Qed.

End MemoryContextSafety.
Print Assumptions MemoryContextSafety.shifted_safe.
Print Assumptions MemoryContextSafety.extended_environment.
Print Assumptions MemoryContextSafety.safe.
