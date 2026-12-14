From PTSrk Require Import Syntax Context Typing Ranks Reduction DefEq AbstractRewriting.
From PTSrk.Combinatory Require Import Core ContextualHilbert HilbertAbstraction HilbertApplicative
  CatalogueEconomy IdentityCatalogue ProductCatalogue SubstitutionCatalogue.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Forward Require Binder Brackets Catalogue Representation Proposal Search Families Abstraction Total.

(** In the family Π(x:A).A both occurrences of A refer to the variable
    abstracted by this construction. The head I is a previously typed term. *)
Definition dependent_head a :
  Search.certificate_for
    (lam (𝓤 a) (shift (Core.identity a) $ var fzero))
    (Π (𝓤 a) (Π (var fzero) (var (fsucc fzero)))).
Proof.
  refine (@Binder.export_body _ 0 _ _ _ _).
  - exact (inhabits (ContextualHilbert.h_universe a)).
  - change (Binder.body ε (𝓤 a) (shift (Core.identity a) $ var fzero)
      (Binder.opened (Π (var fzero) (var (fsucc fzero))) (var fzero))).
    eapply Binder.apply_fixed with (d:=0).
    + exact (inhabits (ContextualHilbert.h_universe a)).
    + exact (inhabits (HilbertAbstraction.identity_atom ContextualHilbert.context_empty a)).
    + apply Binder.bound.
Defined.

Definition all_catalogue (l : CatalogueEconomy.Label) :
  {p : Ground.certificate |
   Ground.read (Some (Search.at_judgment (CatalogueEconomy.subject l)
     (CatalogueEconomy.declared_type l))) p =
   Some (CatalogueEconomy.subject l,CatalogueEconomy.declared_type l)} :=
  exist _ _ (Catalogue.recovers l).

Theorem single_subject :
  inhabited (forall (M A : Term nat 0), @typ nat RankSorts 0 ε M A ->
    {p : Ground.certificate | Ground.read (Some (Search.at_judgment M A)) p = Some (M,A)})
  <-> forall (M A : Term nat 0), @typ nat RankSorts 0 ε M A ->
    exists (c : HilbertApplicative.Code 0) T,
      @typ nat RankSorts 0 ε (HilbertApplicative.expand c) T /\ HilbertApplicative.expand c ↠ᵝ M.
Proof. exact Representation.remaining_goal. Qed.

Definition with_application (worker : Brackets.application_case)
  (M A : Term nat 0) (d : @typ nat RankSorts 0 ε M A) :
  {p : Ground.certificate | Ground.read (Some (Search.at_judgment M A)) p = Some (M,A)} :=
  Brackets.producer worker M A d.

Definition test_label (i : nat) : CatalogueEconomy.Label :=
  match i with
  | 0 => CatalogueEconomy.Constant (CatalogueEconomy.K1 1 0)
  | 1 => CatalogueEconomy.Substitution
      (SubstitutionCatalogue.make SubstitutionCatalogue.S1 0 1 0 0)
  | 2 => CatalogueEconomy.Constant (CatalogueEconomy.K12 1 0 2)
  | _ => CatalogueEconomy.Product (ProductCatalogue.P1 0 1)
  end.

Definition uniform : forall (M A : Term nat 0), @typ nat RankSorts 0 ε M A ->
  {p : Ground.certificate | Ground.read (Some (Search.at_judgment M A)) p = Some (M,A)} :=
  Total.producer.

(** Keep the conversion in the last operator premise of S, under its six
    binders. The result family still mentions both x and g x. *)
Definition box {n} c (E : Term nat n) := lam (𝓤 c) (var fzero) $ E.

Lemma converted_call {n} {Γ : Ctx nat n} {F X D E b c}
  (hf : Γ ⊢ F ⇐ Π D E) (hx : Γ ⊢ X ⇐ D) (hd : Γ ⊢ D ⇐ 𝓤 b)
  (he : Γ & D ⊢ E ⇐ 𝓤 c) : Γ ⊢ F $ X ⇐ subst (box c E) X.
Proof.
  assert (wrapped : Γ & D ⊢ box c E ⇐ 𝓤 c).
  { exact (typ_app _ (typ_λ 0 (@typ_𝓤 nat RankSorts _ _ c 0 eq_refl)
      (@typ_var nat RankSorts _ (Γ & D & 𝓤 c) fzero)) he). }
  apply (typ_app D); [|exact hx].
  eapply typ_conv; [exact hf|exact (typ_Π b c (Nat.max (S b) c) hd wrapped eq_refl)|].
  apply Families.pi_congruent; [reflexivity|symmetry; apply Abstraction.beta_equiv, rtc_in, step_beta].
Qed.

Fixpoint box_tail {n} depth c (T : Term nat n) : Term nat n :=
  match depth,T with
  | S k, Π D E => Π D (box_tail k c E)
  | _, _ => box c T
  end.

Lemma typed_converted_s a b c : @typ nat RankSorts 0 ε (Core.substitution a b c)
  (box_tail 6 c (Core.substitution_type a b c)).
Proof.
  unfold Core.substitution, Core.substitution_type; cbn [box_tail].
  repeat lazymatch goal with
    | |- typ ?Γ (lam ?D _) _ =>
        let h := IdentityCatalogue.infer_original Γ D in eapply typ_λ; [exact h|]
    end.
  lazymatch goal with |- typ ?Γ (?F $ ?X) _ =>
    let hf := IdentityCatalogue.infer_original Γ F in
    let hx := IdentityCatalogue.infer_original Γ X in
    let T := type of hf in let T := eval cbn - [Nat.max] in T in
    lazymatch T with typ _ _ (Π ?D ?E) =>
      let hd := IdentityCatalogue.infer_original Γ D in
      let he := IdentityCatalogue.infer_original (Γ & D) E in
      exact (converted_call hf hx hd he)
    end end.
Qed.

Definition converted_s a b c := uniform _ _ (typed_converted_s a b c).
Theorem converted_s_read a b c :
  let M := Core.substitution a b c in let A := box_tail 6 c (Core.substitution_type a b c) in
  Ground.read (Some (Search.at_judgment M A)) (proj1_sig (converted_s a b c)) = Some (M,A).
Proof. exact (proj2_sig (converted_s a b c)). Qed.

Example converted_s_uses_fair_search :
  Proposal.checked (Core.substitution 0 1 0) (box_tail 6 0 (Core.substitution_type 0 1 0)) = None.
Proof. reflexivity. Qed.

Definition sample i := match i with
  | 4 => proj1_sig (uniform _ _ (Core.identity_typed ε 0))
  | _ => proj1_sig (all_catalogue (test_label i))
  end.
Print Assumptions uniform.
Print Assumptions converted_s_read.
Print Assumptions converted_s_uses_fair_search.
Print Assumptions dependent_head.
Print Assumptions all_catalogue.
Print Assumptions single_subject.
Print Assumptions with_application.
