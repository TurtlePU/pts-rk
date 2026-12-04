(** Literal grades of the ORIGINAL classifier worker. One extra grade
    suffices, independently of derivation depth and conversion-span support.
    Lambda reconstruction increments its WRITTEN domain grade, not the
    recursively returned codomain grade. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateRankBounds CertificateClassifierErasure
  CertificateClassifierBounds.

Module CertificateClassifierGrades.
Import RankEstimate NativeProofCodes.NativeProofCodes
  CertificateRenaming.CertificateRenaming CertificateSubstitution.CertificateSubstitution
  CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds.

Definition result_grade {n} (c : result n) := Nat.max (fst c) (certificate_rank (snd c)).

Lemma parts_grades n (p : Certificate n) :
  fst (parts p)<=certificate_rank p /\
  fst (snd (parts p))<=certificate_rank p /\
  certificate_rank (fst (snd (snd (parts p))))<=certificate_rank p /\
  certificate_rank (snd (snd (snd (parts p))))<=certificate_rank p.
Proof.
  induction p; cbn [parts certificate_rank maximum fold_right fst snd] in *;
    repeat split; lia.
Qed.

Lemma extend_grades n H a (p : Certificate n) R :
  a<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  forall i,result_grade (extend H a p i)<=R.
Proof.
  intros Ha HP HH i; dependent elimination i as [fzero|fsucc i].
  - change (Nat.max a (certificate_rank (rename_certificate p fsucc))<=R).
    rewrite certificate_rename_rank; lia.
  - change (Nat.max (fst (H i)) (certificate_rank (rename_certificate (snd (H i)) fsucc))<=R).
    rewrite certificate_rename_rank; exact (HH i).
Qed.

Theorem execute_grades n (p : Certificate n) : forall G H R,
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  result_grade (execute p G H)<=S R.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R HG HP HH;
    cbn [certificate_rank maximum fold_right] in HP;
    repeat rewrite Nat.max_lub_iff in HP;
    cbn [execute height].
  - unfold result_grade; cbn [certificate_rank fst snd]; lia.
  - specialize (HH i); lia.
  - unfold result_grade; cbn [certificate_rank fst snd]; lia.
  - assert (Hpa : a<=R) by lia.
    assert (Hpp : certificate_rank p<=R) by lia.
    assert (Hpq : certificate_rank q<=R) by lia.
    pose proof (extend_grades n H a p R Hpa Hpp HH) as HH'.
    pose proof (IHq (G & A) (extend H a p) R ltac:(cbn [context_rank];lia) Hpq HH') as HQ.
    destruct (execute q (G & A) (extend H a p)) as [b P];
      unfold result_grade in HQ; cbn [fst snd] in HQ.
    unfold result_grade; cbn [certificate_rank maximum fold_right fst snd];
      repeat apply Nat.max_lub; lia.
  - pose proof (IHp G H R HG ltac:(lia) HH) as HF.
    pose proof (parts_grades _ (snd (execute p G H))) as [Ha [Hb [HPA HPB]]].
    destruct (parts (snd (execute p G H))) as [a [b [PA PB]]];
      cbn [fst snd] in Ha,Hb,HPA,HPB.
    unfold result_grade in HF |- *; cbn [fst snd]; apply Nat.max_lub; [lia|].
    apply certificate_replace_rank; [lia| |].
    + intro i; dependent elimination i as [fzero|fsucc i];
        cbn [fin_match maxRankLiteral]; lia.
    + intro i; dependent elimination i as [fzero|fsucc i];
        cbn [fin_match certificate_rank]; [lia|].
      change (maxRankLiteral (G !! i)<=S R).
      pose proof (lookup_rank _ G i); lia.
  - unfold result_grade; cbn [fst snd]; lia.
Qed.

End CertificateClassifierGrades.
Print Assumptions CertificateClassifierGrades.parts_grades.
Print Assumptions CertificateClassifierGrades.extend_grades.
Print Assumptions CertificateClassifierGrades.execute_grades.
