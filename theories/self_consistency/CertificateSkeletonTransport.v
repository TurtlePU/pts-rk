(** Raw transport through all five original annotated parallel instructions.
    Only stored classifiers and typing fields are inspected; old equality
    interiors are not constructed or traversed. Correctness constructs an
    original checked counterpart with exactly this auxiliary skeleton. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateEqualityOperations CertificateHereditaryCache CertificateTypingSkeleton
  CertificateSkeletonPackets CertificateSkeletonViews CertificateParallelTraces
  CertificateParallelErasure CertificateSubjectReduction CertificateParallelPackets
  CertificateConversionBounds CertificateTypingViews.

Module CertificateSkeletonTransport.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateEqualityOperations.CertificateEqualityOperations CertificateHereditaryCache.CertificateHereditaryCache
  CertificateTypingSkeleton.CertificateTypingSkeleton CertificateSkeletonPackets.CertificateSkeletonPackets
  CertificateSkeletonViews.CertificateSkeletonViews CertificateParallelTraces.CertificateParallelTraces
  CertificateParallelErasure.CertificateParallelErasure.

Definition product_fields {n} (p : Certificate n) : option (nat * (nat * (Certificate n * Certificate (S n)))) :=
  match head p with ProductRule _ _ a b p q=>Some (a,(b,(p,q))) | _=>None end.
Definition lambda_fields {n} (p : Certificate n) : option (nat * (Term nat (S n) * (Certificate n * Certificate (S n)))) :=
  match head p with AbstractionRule _ _ B a p q=>Some (a,(B,(p,q))) | _=>None end.
Definition application_fields {n} (p : Certificate n) : option (Term nat n * (Term nat (S n) * (Certificate n * Certificate n))) :=
  match head p with ApplicationRule _ _ A B p q=>Some (A,(B,(p,q))) | _=>None end.

Fixpoint visit {n} (s : instruction n) : Ctx nat n -> Certificate n -> option (Certificate n) :=
  match s in instruction k return Ctx nat k -> Certificate k -> option (Certificate k) with
  | Stay _ => fun G p=>Some (strip p)
  | Product a b => fun G p=>
      match stored p,product_fields p with
      | Some (r,pc),Some (i,(j,(pa,pb)))=>
          match visit a G pa,visit b (G & source a) pb with
          | Some qa,Some qb=>Some (convert (Π (target a) (target b)) (𝓤 (Nat.max (S i) j)) (type p) r
              (ProductRule (target a) (target b) i j qa (binder G (source a) (target a) i (strip pa) qb)) (strip pc))
          | _,_=>None end
      | _,_=>None end
  | Lambda a b => fun G p=>
      match stored p,lambda_fields p with
      | Some (r,pc),Some (i,(C,(pa,pb)))=>
          match visit a G pa,visit b (G & source a) pb with
          | Some qa,Some qb=>Some (convert (lam (target a) (target b)) (Π (target a) C) (type p) r
              (AbstractionRule (target a) (target b) C i qa (binder G (source a) (target a) i (strip pa) qb)) (strip pc))
          | _,_=>None end
      | _,_=>None end
  | Application f u => fun G p=>
      match stored p,application_fields p with
      | Some (r,pc),Some (A,(B,(pf,pu)))=>
          match visit f G pf,visit u G pu with
          | Some qf,Some qu=>Some (convert (app (target f) (target u)) (B ◁ target u) (type p) r
              (ApplicationRule (target f) (target u) A B qf qu) (strip pc))
          | _,_=>None end
      | _,_=>None end
  | Beta Ann b u => fun G p=>
      match stored p,application_fields p with
      | Some (r,pc),Some (A,(B,(pf,pu)))=>
          match lambda_fields pf with
          | Some (i,(C,(pa,pb)))=>
              match visit b (G & Ann) pb,visit u G pu with
              | Some qb,Some qu=>Some (convert (target b ◁ target u) (C ◁ target u) (type p) r
                  (substitute G (target u) qb (convert (target u) A Ann i qu (strip pa))) (strip pc))
              | _,_=>None end
          | None=>None end
      | _,_=>None end
  end.

Theorem visit_correct n (s : instruction n) : forall G T (P : CertificateFor G (source s) T),
  cached (raw P) -> exists Q : CertificateFor G (target s) T,
    cached (raw Q) /\ visit s G (raw P)=Some (strip (raw Q)).
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G T P HP; cbn [source target] in *.
  - exists P; split; [exact HP|reflexivity].
  - destruct (stored_view _ _ _ _ P HP) as [r [PC EC]].
    destruct (product_view _ _ _ _ _ P (cached_core _ _ HP)) as [i [j [PA [PB [e [HE [EP [CA CB]]]]]]]].
    destruct (IHa G _ PA CA) as [QA [CQA EQA]],(IHb _ _ PB CB) as [QB [CQB EQB]].
    pose (QB' := binder_certificate PA (erase a) (erase_correct _ a) QB).
    pose (Q := conversion_certificate (product_certificate QA QB') PC e HE).
    exists Q; split.
    + change (cached (raw QA) /\ cached (raw QB')); split; [exact CQA|].
      apply CertificateParallelPackets.binder_cached; exact CQB.
    + cbn [visit]; unfold product_fields; rewrite EC,EP,EQA,EQB.
      rewrite (proj2 (proj2 (raw_checked P))).
      unfold Q; rewrite <-convert_agreement; cbn [product_certificate raw strip].
      rewrite (binder_agreement _ _ _ _ _ _ _ PA (erase a) (erase_correct _ a) QB); reflexivity.
  - destruct (stored_view _ _ _ _ P HP) as [r [PC EC]].
    destruct (lambda_view _ _ _ _ _ P (cached_core _ _ HP)) as [i [C [PA [PB [e [HE [EP [CA CB]]]]]]]].
    destruct (IHa G _ PA CA) as [QA [CQA EQA]],(IHb _ _ PB CB) as [QB [CQB EQB]].
    pose (QB' := binder_certificate PA (erase a) (erase_correct _ a) QB).
    assert (EE : witnessed (Transitivity (eq_product (Symmetry (erase a)) (Refl C)) e)
      (Π (target a) C) T).
    { eapply trans_witnessed; [|exact HE].
      apply product_witnessed; [apply symmetry_witnessed,erase_correct|repeat split; reflexivity]. }
    pose (Q := conversion_certificate (lambda_certificate QA QB') PC _ EE).
    exists Q; split.
    + change (cached (raw QA) /\ cached (raw QB')); split; [exact CQA|].
      apply CertificateParallelPackets.binder_cached; exact CQB.
    + cbn [visit]; unfold lambda_fields; rewrite EC,EP,EQA,EQB.
      rewrite (proj2 (proj2 (raw_checked P))).
      unfold Q; rewrite <-convert_agreement; cbn [lambda_certificate raw strip].
      rewrite (binder_agreement _ _ _ _ _ _ _ PA (erase a) (erase_correct _ a) QB); reflexivity.
  - destruct (stored_view _ _ _ _ P HP) as [r [PC EC]].
    destruct (application_view _ _ _ _ _ P (cached_core _ _ HP)) as [A [B [PF [PU [e [HE [EP [CF CU]]]]]]]].
    destruct (IHf G _ PF CF) as [QF [CQF EQF]],(IHu G _ PU CU) as [QU [CQU EQU]].
    assert (EE : witnessed (Transitivity (equal_substitution B (Symmetry (erase u))) e) (B ◁ target u) T).
    { eapply trans_witnessed; [|exact HE].
      apply equal_substitution_witnessed,symmetry_witnessed,erase_correct. }
    pose (Q := conversion_certificate (application_certificate QF QU) PC _ EE).
    exists Q; split; [exact (conj CQF CQU)|].
    cbn [visit]; unfold application_fields; rewrite EC,EP,EQF,EQU.
    rewrite (proj2 (proj2 (raw_checked P))); reflexivity.
  - destruct (stored_view _ _ _ _ P HP) as [r [PC EC]].
    destruct (application_view _ _ _ _ _ P (cached_core _ _ HP)) as [A [B [PF [PU [e [HE [EP [CF CU]]]]]]]].
    destruct (lambda_view _ _ _ _ _ PF (cached_core _ _ CF)) as [i [C [PA [PB [f [HF [EF [CA CB]]]]]]]].
    destruct (CertificateParallelErasure.project_product _ f _ _ _ _ HF) as [d [c [HD [HC Hrest]]]].
    destruct (IHb _ _ PB CB) as [QB [CQB EQB]],(IHu G _ PU CU) as [QU [CQU EQU]].
    pose (QU' := conversion_certificate QU PA (Symmetry d) (symmetry_witnessed _ _ _ _ HD)).
    assert (EE : witnessed (Transitivity (equal_substitution C (Symmetry (erase u)))
      (Transitivity (CertificateSubjectReduction.substitute_equality c (source u)) e)) (C ◁ target u) T).
    { eapply trans_witnessed; [apply equal_substitution_witnessed,symmetry_witnessed,erase_correct|].
      eapply trans_witnessed; [apply CertificateSubjectReduction.substitute_witnessed; exact HC|exact HE]. }
    pose (Q := conversion_certificate (substitution_certificate QB QU') PC _ EE).
    exists Q; split.
    + change (core (raw (substitution_certificate QB QU'))).
      apply cached_core,substituted_cached; [exact CQB|].
      change (core (raw QU)); apply cached_core; exact CQU.
    + cbn [visit]; unfold application_fields,lambda_fields; rewrite EC,EP,EF,EQB,EQU.
      rewrite (proj2 (proj2 (raw_checked P))).
      unfold Q; rewrite <-convert_agreement,<-substitute_agreement; reflexivity.
Qed.

End CertificateSkeletonTransport.
Print Assumptions CertificateSkeletonTransport.visit.
Print Assumptions CertificateSkeletonTransport.visit_correct.
