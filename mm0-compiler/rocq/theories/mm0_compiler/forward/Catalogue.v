From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.Combinatory Require Import CatalogueEconomy MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax
  MM0SyntaxSoundness MM0ComputationalAdequacy MM0CatalogueAdequacy MM0CatalogueRealization.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Forward Require Lower.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax
  MM0SyntaxSoundness MM0CatalogueAdequacy.
Module C := MM0ComputationalAdequacy.
Module R := MM0CatalogueRealization.MM0CatalogueRealization.

(** Proof-producing counterparts to the logical catalogue realization.
    Recursion inspects finite syntax, ranks and the computed fold result. *)
Definition proof := Derivation all_axioms.
Definition rule name es (sorted : Forall2 (SortedExpr []) es (variables (axiom_rule name)))
  (children : Derivations all_axioms
    (map (substitute_atom (C.arguments es)) (premises (axiom_rule name)))) :
  proof (substitute_atom (C.arguments es) (conclusion (axiom_rule name))) :=
  use_axiom _ name _ (all_axioms_complete _) (C.arguments_sorted _ _ sorted) children.

Definition maximum a b : proof (aMax (quote_nat a) (quote_nat b) (quote_nat (Nat.max a b))).
Proof.
  revert b; induction a; intros [|b].
  - apply (rule A_max0 [EZ]); repeat constructor.
  - apply (rule A_max0 [quote_nat (S b)]); repeat constructor; apply quote_nat_sorted.
  - apply (rule A_maxz [quote_nat (S a)]); repeat constructor; apply quote_nat_sorted.
  - apply (rule A_maxs [quote_nat a; quote_nat b; quote_nat (Nat.max a b)]).
    + repeat constructor; apply quote_nat_sorted.
    + constructor; [apply IHa|constructor].
Defined.

Definition stel a b c : proof (aStel (quote_nat a) (quote_nat b) (quote_nat c)
  (substitution_telescope a b c)).
Proof.
  apply (rule A_st [quote_nat a; quote_nat b; quote_nat c;
    quote_nat (Nat.max (S a) (S b)); quote_nat (Nat.max (Nat.max (S a) (S b)) c);
    quote_nat (Nat.max (S a) b)]).
  - repeat constructor; apply quote_nat_sorted.
  - constructor; [exact (maximum (S a) (S b))|].
    constructor; [exact (maximum (Nat.max (S a) (S b)) c)|].
    constructor; [exact (maximum (S a) b)|constructor].
Defined.

Lemma cons_fields A rank L : SortedExpr [] (ECons A rank L) TEL ->
  SortedExpr [] A TM /\ SortedExpr [] rank NAT /\ SortedExpr [] L TEL.
Proof. inversion 1; auto. Qed.

Fixpoint prefix k L (s : SortedExpr [] L TEL) (bound : k <= telescope_length L) {struct k} :
  proof (aPrefix (quote_nat k) L (telescope_prefix k L)).
Proof.
  destruct k as [|k].
  - apply (rule A_p0 [L]); repeat constructor; assumption.
  - destruct L; cbn [telescope_length] in bound; try solve [exfalso; lia].
    destruct (cons_fields _ _ _ s) as [sA [sr sL]].
    apply (rule A_ps [quote_nat k; L2; L1; L3; telescope_prefix k L3]).
    + repeat constructor; auto using quote_nat_sorted, R.telescope_prefix_sorted.
    + constructor; [exact (prefix k L3 sL (proj2 (Nat.succ_le_mono _ _) bound))|constructor].
Defined.

Fixpoint form L e D E M T (valid : fold_form L e D E = Some (M,T))
  (sL : SortedExpr [] L TEL) (sD : SortedExpr [] D TM) (sE : SortedExpr [] E TM)
  {struct L} : proof (aForm (quote_nat e) L D E M T).
Proof.
  destruct L; cbn [fold_form] in valid; try discriminate.
  - destruct e; [|discriminate]. injection valid as <- <-.
    apply (rule A_f0 [D;E]); repeat constructor; assumption.
  - destruct (decode_nat L2) as [a|] eqn:Ha; [|discriminate].
    apply decode_nat_exact in Ha; subst L2.
    destruct (cons_fields _ _ _ sL) as [sA [_ tail]].
    destruct e as [|e].
    + destruct (fold_form L3 0 D E) as [[m t]|] eqn:child; [|discriminate].
      destruct t; try discriminate. destruct (decode_nat t) as [b|] eqn:Hb; [|discriminate].
      apply decode_nat_exact in Hb; subst t. injection valid as <- <-.
      destruct (C.form_sorted _ _ _ _ _ _ (R.fold_form_complete _ _ _ _ _ _ child) tail sD sE) as [sm st].
      apply (rule A_fp [quote_nat a;quote_nat b;quote_nat (Nat.max (S a) b);L1;D;E;m;L3]).
      * repeat constructor; auto using quote_nat_sorted.
      * constructor; [exact (form _ _ _ _ _ _ child tail sD sE)|].
        constructor; [exact (maximum (S a) b)|constructor].
    + destruct (fold_form L3 e D E) as [[m t]|] eqn:child; [|discriminate].
      injection valid as <- <-.
      destruct (C.form_sorted _ _ _ _ _ _ (R.fold_form_complete _ _ _ _ _ _ child) tail sD sE) as [sm st].
      apply (rule A_fl [quote_nat e;quote_nat a;L1;D;E;m;t;L3]).
      * repeat constructor; auto using quote_nat_sorted.
      * constructor; [exact (form _ _ _ _ _ _ child tail sD sE)|constructor].
Defined.

Local Ltac sort_source :=
  repeat first [assumption | apply quote_nat_sorted |
    apply R.telescope_prefix_sorted | constructor |
    progress (cbn [ti tk tp tpx t1 ts substitution_telescope
      v0 v1 v2 v3 v4 one two three four six])].


Definition realize_row row f M T (Hf : row_input row = Some f)
  (computed : fold_form (telescope f) (exposure f) (body f) (body_type f) = Some (M,T)) :
  proof (aAx M T).
Proof.
  destruct (R.row_input_sorted _ _ Hf) as [sL [sD sE]].
  destruct (C.form_sorted _ _ _ _ _ _ (R.fold_form_complete _ _ _ _ _ _ computed)
    sL sD sE) as [HM HT].
  pose (HF := form _ _ _ _ _ _ computed sL sD sE).
  clearbody HF.
  destruct row; cbn [row_input] in Hf; try (injection Hf as <-);
    cbn [exposure telescope body body_type] in HF.
  - apply (rule A_coreI [quote_nat a; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_coreK [quote_nat a; quote_nat b; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_coreS [quote_nat a; quote_nat b; quote_nat c;
      substitution_telescope a b c; M; T]); [sort_source |].
    constructor; [exact (stel a b c) |].
    constructor; [exact HF | constructor].
  - apply (rule A_coreP [quote_nat a; quote_nat b;
      quote_nat (Nat.max (S a) b); M; T]); [sort_source |].
    constructor; [exact (maximum (S a) b) |].
    constructor; [exact HF | constructor].
  - apply (rule A_typeI [quote_nat a; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_typeK [quote_nat a; quote_nat b; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_typeS [quote_nat a; quote_nat b; quote_nat c; quote_nat e;
      substitution_telescope a b c; M; T]); [sort_source |].
    constructor; [exact (stel a b c) |].
    constructor; [exact HF | constructor].
  - apply (rule A_exposeP [quote_nat a; quote_nat b; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_sortP1 [quote_nat a; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_sortP2 [quote_nat a; quote_nat b; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_sortP3 [quote_nat a; quote_nat b; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_sortI [quote_nat a; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - apply (rule A_sortK2p [quote_nat a; quote_nat b; quote_nat d;
      telescope_prefix 2 (tk (quote_nat a) (quote_nat b)); M; T]); [sort_source |].
    constructor.
    + apply (prefix 2 (tk (quote_nat a) (quote_nat b))); [sort_source | cbn; lia].
    + constructor; [exact HF | constructor].
  - apply (rule A_sortK2l [quote_nat a; quote_nat b; quote_nat d;
      telescope_prefix 2 (tk (quote_nat a) (quote_nat b)); M; T]); [sort_source |].
    constructor.
    + apply (prefix 2 (tk (quote_nat a) (quote_nat b))); [sort_source | cbn; lia].
    + constructor; [exact HF | constructor].
  - apply (rule A_sortK3 [quote_nat a; quote_nat b; quote_nat d; quote_nat e;
      telescope_prefix 3 (tk (quote_nat a) (quote_nat b)); M; T]); [sort_source |].
    constructor.
    + apply (prefix 3 (tk (quote_nat a) (quote_nat b))); [sort_source | cbn; lia].
    + constructor; [exact HF | constructor].
  - apply (rule A_sortK4 [quote_nat a; quote_nat b; quote_nat d; quote_nat e; M; T]); [sort_source |].
    constructor; [exact HF | constructor].
  - destruct (k <=? 3) eqn:HK; [|discriminate].
    injection Hf as <-; cbn [exposure telescope body body_type] in HF.
    apply Nat.leb_le in HK.
    apply (rule A_sortS [quote_nat a; quote_nat b; quote_nat c; quote_nat d;
      quote_nat e; quote_nat k; substitution_telescope a b c;
      telescope_prefix (3+k) (substitution_telescope a b c); M; T]); [sort_source |].
    constructor; [exact (stel a b c) |].
    constructor.
    + apply (prefix (3+k) (substitution_telescope a b c)); [sort_source | cbn; lia].
    + constructor; [exact HF | constructor].
Defined.

Definition row row_id M T (computed : evaluate_row row_id = Some (M,T)) : proof (aAx M T).
Proof.
  unfold evaluate_row in computed. destruct (row_input row_id) as [f|] eqn:Hf; [|discriminate].
  exact (realize_row row_id f M T Hf computed).
Defined.

Definition certificate (l : CatalogueEconomy.Label) : Lower.realizes
  (aH (quote_term (CatalogueEconomy.subject l)) (quote_term (CatalogueEconomy.declared_type l))).
Proof.
  apply Lower.compile.
  apply (rule A_h_scheme [quote_term (CatalogueEconomy.subject l); quote_term (CatalogueEconomy.declared_type l)]).
  - repeat constructor; apply quote_term_sorted.
  - constructor; [exact (row _ _ _ (catalogue_rows_complete l))|constructor].
Defined.

Theorem recovers l : Ground.read (Some (aH (quote_term (CatalogueEconomy.subject l))
  (quote_term (CatalogueEconomy.declared_type l)))) (proj1_sig (certificate l)) =
  Some (CatalogueEconomy.subject l,CatalogueEconomy.declared_type l).
Proof. apply Lower.accepts. Qed.

Print Assumptions certificate.
Print Assumptions recovers.
