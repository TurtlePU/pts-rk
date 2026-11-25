From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks AbstractRewriting Reduction DefEq.
From PTSrk.Combinatory Require Import Hilbert CatalogueCompact CatalogueEconomy
  MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness MM0NativeSyntax
  MM0ComputationalAdequacy MM0NativeReduction MM0CatalogueAdequacy
  MM0CatalogueRealization MM0HilbertAdequacy.
Import ListNotations.

(** The generated 52-rule MM0 view omits sortP1 and sortK2p/sortK2l. Its Hilbert
    judgments coincide with the 61/65-shape systems. The atom predicate
    itself intentionally has fewer derivations: P4/P5 and K12/K14 are
    derived proofs. *)
Module MM0Compact.
Import MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness MM0NativeSyntax
  MM0ComputationalAdequacy MM0NativeReduction MM0CatalogueAdequacy MM0CatalogueRealization.

Definition retained_axiom name :=
  match name with A_sortP1 | A_sortK2p | A_sortK2l => false | _ => true end.
Definition compact_axioms := filter retained_axiom all_axioms.

Lemma compact_contains name : retained_axiom name = true -> In name compact_axioms.
Proof. destruct name; cbv [compact_axioms retained_axiom all_axioms filter In]; intro H; try discriminate; tauto. Qed.

Definition computational (a : Atom) := fst a <> PAx /\ fst a <> PH.

Lemma computational_premises name sigma :
  computational (substitute_atom sigma (conclusion (axiom_rule name))) ->
  retained_axiom name = true /\
  Forall computational (map (substitute_atom sigma) (premises (axiom_rule name))).
Proof.
  destruct name; cbn [computational substitute_atom axiom_rule conclusion premises
    aLe aLt aMax aLift aSub aRed aStel aPrefix aForm aAx aH fst map];
    intros [HA HH]; try contradiction.
  all: split; [reflexivity |].
  all: repeat constructor; discriminate.
Qed.

Lemma conditional_forall {A : Type} (P Q : A -> Prop) xs :
  Forall (fun a => P a -> Q a) xs -> Forall P xs -> Forall Q xs.
Proof.
  intro H; induction H; intro HP; inversion HP; subst; constructor; auto.
Qed.

Theorem restrict_computational names a (p : Derivation names a) :
  computational a -> inhabited (Derivation compact_axioms a).
Proof.
  induction p using Derivation_ind' with
    (P0 := fun ps _ => Forall (fun a => computational a ->
      inhabited (Derivation compact_axioms a)) ps).
  - intro HC; destruct (computational_premises _ _ HC) as [HN HP].
    match goal with IH : Forall _ _ |- _ =>
      pose proof (conditional_forall _ _ _ IH HP) as HQ end.
    destruct (inhabited_derivations _ _ HQ) as [q].
    constructor; apply use_axiom; auto using compact_contains.
  - constructor.
  - constructor; assumption.
Qed.

Lemma restrict_computation a : inhabited (Derivation all_axioms a) ->
  computational a -> inhabited (Derivation compact_axioms a).
Proof. intros [p] H; exact (restrict_computational _ _ p H). Qed.

Lemma source_rule name (HN : retained_axiom name = true) es :
  Forall2 (SortedExpr []) es (variables (axiom_rule name)) ->
  Forall (fun a => inhabited (Derivation compact_axioms a))
    (map (substitute_atom (arguments es)) (premises (axiom_rule name))) ->
  inhabited (Derivation compact_axioms
    (substitute_atom (arguments es) (conclusion (axiom_rule name)))).
Proof.
  intros HS HP; destruct (inhabited_derivations _ _ HP) as [p].
  constructor; apply use_axiom; [apply compact_contains, HN |
    apply arguments_sorted, HS | exact p].
Qed.

Local Ltac restrict := apply restrict_computation; [| split; discriminate].

Lemma source_form_complete e L D E M T : Form e L D E M T ->
  SortedExpr [] L TEL -> SortedExpr [] D TM -> SortedExpr [] E TM ->
  inhabited (Derivation compact_axioms (aForm (quote_nat e) L D E M T)).
Proof. intros; restrict; apply MM0ComputationalAdequacy.source_form_complete; assumption. Qed.
Lemma source_stel_complete a b c :
  inhabited (Derivation compact_axioms
    (aStel (quote_nat a) (quote_nat b) (quote_nat c) (s_telescope a b c))).
Proof. restrict; apply MM0ComputationalAdequacy.source_stel_complete. Qed.
Lemma source_max_complete a b :
  inhabited (Derivation compact_axioms
    (aMax (quote_nat a) (quote_nat b) (quote_nat (Nat.max a b)))).
Proof. restrict; apply MM0ComputationalAdequacy.source_max_complete. Qed.
Lemma source_telescope_prefix k L : SortedExpr [] L TEL ->
  k <= MM0CatalogueAdequacy.telescope_length L ->
  inhabited (Derivation compact_axioms (aPrefix (quote_nat k) L (telescope_prefix k L))).
Proof. intros; restrict; apply MM0CatalogueRealization.source_telescope_prefix; assumption. Qed.

Definition retained_row row :=
  match row with sortP1 _ _ _ | sortK2p _ _ _ | sortK2l _ _ _ => False | _ => True end.

Local Ltac sort_source :=
  repeat first [assumption | apply quote_nat_sorted |
    apply telescope_prefix_sorted | constructor |
    progress (cbn [ti tk tp tpx t1 ts substitution_telescope s_telescope
      v0 v1 v2 v3 v4 one two three four six])].
Local Ltac use_form :=
  match goal with HF : Form ?e ?L ?D ?E ?M ?T |- _ =>
    apply (source_form_complete e L D E M T HF); sort_source end.

Theorem row_source_realization row M T : retained_row row -> evaluate_row row = Some (M,T) ->
  inhabited (Derivation compact_axioms (aAx M T)).
Proof.
  intros HR HE; destruct (row_form _ _ _ HE) as [f [Hf [HF [HM HT]]]].
  destruct row; cbn [row_input] in Hf; try (injection Hf as <-);
    cbn [exposure telescope body body_type] in HF.
  - apply (source_rule A_coreI eq_refl [quote_nat a; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - apply (source_rule A_coreK eq_refl [quote_nat a; quote_nat b; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - apply (source_rule A_coreS eq_refl [quote_nat a; quote_nat b; quote_nat c;
      substitution_telescope a b c; M; T]); [sort_source |].
    constructor; [exact (source_stel_complete a b c) |].
    constructor; [use_form | constructor].
  - apply (source_rule A_coreP eq_refl [quote_nat a; quote_nat b;
      quote_nat (Nat.max (S a) b); M; T]); [sort_source |].
    constructor; [exact (source_max_complete (S a) b) |].
    constructor; [use_form | constructor].
  - apply (source_rule A_typeI eq_refl [quote_nat a; quote_nat e; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - apply (source_rule A_typeK eq_refl [quote_nat a; quote_nat b; quote_nat e; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - apply (source_rule A_typeS eq_refl [quote_nat a; quote_nat b; quote_nat c; quote_nat e;
      substitution_telescope a b c; M; T]); [sort_source |].
    constructor; [exact (source_stel_complete a b c) |].
    constructor; [use_form | constructor].
  - apply (source_rule A_exposeP eq_refl [quote_nat a; quote_nat b; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - contradiction.
  - apply (source_rule A_sortP2 eq_refl [quote_nat a; quote_nat b; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - apply (source_rule A_sortP3 eq_refl [quote_nat a; quote_nat b; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - apply (source_rule A_sortI eq_refl [quote_nat a; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - contradiction.
  - contradiction.
  - apply (source_rule A_sortK3 eq_refl [quote_nat a; quote_nat b; quote_nat d; quote_nat e;
      telescope_prefix 3 (tk (quote_nat a) (quote_nat b)); M; T]); [sort_source |].
    constructor.
    + apply (source_telescope_prefix 3 (tk (quote_nat a) (quote_nat b))); [sort_source | cbn; lia].
    + constructor; [use_form | constructor].
  - apply (source_rule A_sortK4 eq_refl [quote_nat a; quote_nat b; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [use_form | constructor].
  - destruct (k <=? 3) eqn:HK; [|discriminate].
    injection Hf as <-; cbn [exposure telescope body body_type] in HF.
    apply Nat.leb_le in HK.
    apply (source_rule A_sortS eq_refl [quote_nat a; quote_nat b; quote_nat c; quote_nat d;
      quote_nat e; quote_nat k; substitution_telescope a b c;
      telescope_prefix (3+k) (substitution_telescope a b c); M; T]); [sort_source |].
    constructor; [exact (source_stel_complete a b c) |].
    constructor.
    + apply (source_telescope_prefix (3+k) (substitution_telescope a b c)); [sort_source | cbn; lia].
    + constructor; [use_form | constructor].
Qed.

Theorem catalogue_source_realization l :
  inhabited (Derivation compact_axioms
    (aAx (quote_term (CatalogueCompact.subject l))
      (quote_term (CatalogueCompact.declared_type l)))).
Proof.
  apply (row_source_realization (label_row (CatalogueCompact.embed l))).
  - destruct l as [p|p|p|p].
    + destruct p; exact I.
    + destruct p; exact I.
    + destruct p; exact I.
    + destruct p as [shape a b c d]; destruct shape; exact I.
  - apply catalogue_rows_complete.
Qed.

Local Ltac sorted_quotes :=
  repeat first [apply quote_term_sorted | apply quote_nat_sorted | constructor].

Theorem catalogue_source_hilbert M T : CatalogueCompact.Derives M T ->
  inhabited (Derivation compact_axioms (aH (quote_term M) (quote_term T))).
Proof.
  intro H; induction H.
  - apply (source_rule A_h_universe eq_refl [quote_nat i]); sorted_quotes.
  - apply (source_rule A_h_scheme eq_refl [quote_term (CatalogueCompact.subject l); quote_term (CatalogueCompact.declared_type l)]).
    + sorted_quotes.
    + constructor; [apply catalogue_source_realization | constructor].
  - apply (source_rule A_h_apply eq_refl       [quote_term f; quote_term x; quote_term A; quote_term B; quote_term (subst B x)]).
    + sorted_quotes.
    + constructor; [exact IHDerives1 |]. constructor; [exact IHDerives2 |].
      constructor; [restrict; apply (proj2 (literal_substitution_exact _ _ _ _)); reflexivity | constructor].
  - apply def_equiv_prop in H1 as [u [HA HB]].
    apply (source_rule A_h_convert eq_refl       [quote_term M; quote_term A; quote_term B; quote_term u; quote_nat r]).
    + sorted_quotes.
    + constructor; [exact IHDerives1 |]. constructor; [exact IHDerives2 |].
      constructor; [restrict; apply (proj2 (literal_reduction_exact _ _ _)), HA |].
      constructor; [restrict; apply (proj2 (literal_reduction_exact _ _ _)), HB | constructor].
  - apply (source_rule A_h_subject eq_refl [quote_term M; quote_term N; quote_term A]).
    + sorted_quotes.
    + constructor; [exact IHDerives |].
      constructor; [restrict; apply (proj2 (literal_reduction_exact _ _ _)), H0 | constructor].
  - apply (source_rule A_h_type eq_refl [quote_term M; quote_term A; quote_term B]).
    + sorted_quotes.
    + constructor; [exact IHDerives |].
      constructor; [restrict; apply (proj2 (literal_reduction_exact _ _ _)), H0 | constructor].
Qed.
Theorem source_hilbert_exact (M T : Term nat 0) :
  inhabited (Derivation compact_axioms (aH (quote_term M) (quote_term T)))
    <-> CatalogueCompact.Derives M T.
Proof.
  split; [intros [p] | apply catalogue_source_hilbert].
  apply CatalogueCompact.reference_to_compact.
  exact (MM0HilbertAdequacy.source_hilbert_sound _ _ _ p).
Qed.

(** Equality of the actual Hilbert queries, for arbitrary accepted raw
    codes, with no native typing or well-scoping premises. *)
Theorem reference_hilbert_equivalent M T :
  inhabited (Derivation all_axioms (aH M T)) <->
  inhabited (Derivation compact_axioms (aH M T)).
Proof.
  split; intros [p];
    destruct (MM0HilbertAdequacy.source_hilbert_reconstruct _ _ _ p)
      as [m [t [-> [-> H]]]].
  - apply catalogue_source_hilbert, CatalogueCompact.reference_to_compact, H.
  - apply MM0HilbertAdequacy.catalogue_source_hilbert, H.
Qed.

Print Assumptions compact_contains.
Print Assumptions computational_premises.
Print Assumptions conditional_forall.
Print Assumptions restrict_computational.
Print Assumptions restrict_computation.
Print Assumptions source_rule.
Print Assumptions source_form_complete.
Print Assumptions source_stel_complete.
Print Assumptions source_max_complete.
Print Assumptions source_telescope_prefix.
Print Assumptions row_source_realization.
Print Assumptions catalogue_source_realization.
Print Assumptions catalogue_source_hilbert.
Print Assumptions source_hilbert_exact.
Print Assumptions reference_hilbert_equivalent.
End MM0Compact.
