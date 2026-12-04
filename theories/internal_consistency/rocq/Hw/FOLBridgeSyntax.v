(** Exact H-signature adapter to the pinned implication/universal FOL fragment.
    Equality is an ordinary binary predicate here; no quotient is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia Vectors.Vector.
From Hw Require Import Syntax Hilbert Theories.
Module HSyntax := Syntax.
Module HTheory := Theories.
From FOL Require Import FragmentSyntax.

Set Implicit Arguments.
Set Printing Depth 10.

Definition h_fol_functions : Core.funcs_signature :=
  {| Core.syms := unit; Core.ar_syms := fun _ => 1 |}.
Definition h_fol_predicates : Core.preds_signature :=
  {| Core.preds := bool; Core.ar_preds := fun _ => 2 |}.
#[local] Existing Instance h_fol_functions.
#[local] Existing Instance h_fol_predicates.
Definition h_fol_term := @Core.term h_fol_functions.
Definition h_fol_formula := @Core.form h_fol_functions h_fol_predicates
  Core.FragmentSyntax.frag_operators Core.falsity_on.

Definition h_fol_false : HSyntax.formula :=
  HSyntax.Not (HSyntax.All (HSyntax.Eq (HSyntax.Var 0) (HSyntax.Var 0))).

Definition h_vec1 {A} (x : A) : Vector.t A 1 :=
  Vector.cons A x 0 (Vector.nil A).
Definition h_vec2 {A} (x y : A) : Vector.t A 2 :=
  Vector.cons A x 1 (h_vec1 y).

Fixpoint h_decode_term (t : h_fol_term) : HSyntax.term :=
  match t with
  | Core.var n => HSyntax.Var n
  | Core.func _ v => HSyntax.Fn1 0 (Vector.hd (Vector.map h_decode_term v))
  end.

Fixpoint h_encode_term (t : HSyntax.term) : h_fol_term :=
  match t with
  | HSyntax.Var n => Core.var n
  | HSyntax.Fn1 _ t => Core.func tt (h_vec1 (h_encode_term t))
  | _ => Core.var 0
  end.

Fixpoint h_decode {ff} (p : @Core.form h_fol_functions h_fol_predicates
    Core.FragmentSyntax.frag_operators ff) : HSyntax.formula :=
  match p with
  | Core.falsity => h_fol_false
  | Core.atom b v =>
      let w := Vector.map h_decode_term v in
      if b then HSyntax.Eq (Vector.hd w) (Vector.hd (Vector.tl w))
      else HSyntax.Rel2 0 (Vector.hd w) (Vector.hd (Vector.tl w))
  | Core.bin _ p q => HSyntax.Imp (h_decode p) (h_decode q)
  | Core.quant _ p => HSyntax.All (h_decode p)
  end.

Fixpoint h_encode (p : HSyntax.formula) : h_fol_formula :=
  match p with
  | HSyntax.Eq t u => Core.atom true (h_vec2 (h_encode_term t) (h_encode_term u))
  | HSyntax.Rel2 _ t u => Core.atom false (h_vec2 (h_encode_term t) (h_encode_term u))
  | HSyntax.Imp p q => Core.bin Core.FragmentSyntax.Impl (h_encode p) (h_encode q)
  | HSyntax.Not p => Core.bin Core.FragmentSyntax.Impl (h_encode p) Core.falsity
  | HSyntax.All p => Core.quant Core.FragmentSyntax.All (h_encode p)
  | _ => Core.falsity
  end.

Lemma h_vec1_eta {A} (v : Vector.t A 1) : v = h_vec1 (Vector.hd v).
Proof.
  refine (Vector.caseS' v (fun v => v = h_vec1 (Vector.hd v)) _).
  intros x w. exact (Vector.case0
    (fun w => Vector.cons A x 0 w = h_vec1 x) eq_refl w).
Qed.

Lemma h_vec2_eta {A} (v : Vector.t A 2) :
  v = h_vec2 (Vector.hd v) (Vector.hd (Vector.tl v)).
Proof.
  refine (Vector.caseS' v (fun v => v = h_vec2 (Vector.hd v)
    (Vector.hd (Vector.tl v))) _).
  intros x w. unfold h_vec2. cbn. now rewrite <- h_vec1_eta.
Qed.

Lemma h_decode_term_language t : HTheory.term_wf HTheory.TH (h_decode_term t) = true.
Proof.
  induction t as [n|f v IH] using Core.term_ind; cbn; [reflexivity|].
  destruct f. rewrite (h_vec1_eta v). cbn. apply IH. rewrite (h_vec1_eta v). constructor.
Qed.

Lemma h_decode_language {ff} (p : @Core.form h_fol_functions h_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  HTheory.formula_wf HTheory.TH (h_decode p) = true.
Proof.
  induction p as [|flag b v|flag op p IHp q IHq|flag op p IHp]; cbn.
  - reflexivity.
  - rewrite (h_vec2_eta v). cbn. destruct b; cbn;
      now rewrite !h_decode_term_language.
  - now rewrite IHp, IHq.
  - exact IHp.
Qed.

Lemma h_decode_encode_term t : HTheory.term_wf HTheory.TH t = true ->
  h_decode_term (h_encode_term t) = t.
Proof.
  induction t; cbn; intro H; try discriminate; [reflexivity|].
  destruct n; cbn in H; try discriminate. f_equal. now apply IHt.
Qed.

Lemma h_decode_term_subst sigma t :
  h_decode_term (Core.subst_term sigma t) =
  HSyntax.subst_term (fun n => h_decode_term (sigma n)) (h_decode_term t).
Proof.
  induction t as [n|f v IH] using Core.term_ind; cbn; [reflexivity|].
  destruct f. rewrite (h_vec1_eta v). cbn. f_equal. apply IH. rewrite (h_vec1_eta v). constructor.
Qed.

Lemma h_decode_term_shift t :
  h_decode_term (Core.subst_term (fun n => Core.var (S n)) t) =
  HSyntax.ren_term S (h_decode_term t).
Proof. rewrite h_decode_term_subst. symmetry. apply HSyntax.ren_term_as_subst. Qed.

Lemma h_decode_subst {ff} sigma (p : @Core.form h_fol_functions h_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  h_decode (Core.subst_form sigma p) =
  HSyntax.subst (fun n => h_decode_term (sigma n)) (h_decode p).
Proof.
  revert sigma. induction p as [|flag b v|flag op p IHp q IHq|flag op p IHp]; intro sigma; cbn.
  - reflexivity.
  - rewrite (h_vec2_eta v). cbn. rewrite !h_decode_term_subst.
    destruct b; reflexivity.
  - now rewrite IHp, IHq.
  - rewrite IHp. f_equal. apply HSyntax.subst_ext.
    intros [|n]; cbn [Core.up Core.scons Core.funcomp HSyntax.up_subst];
      [reflexivity|apply h_decode_term_shift].
Qed.

Lemma h_decode_shift {ff} (p : @Core.form h_fol_functions h_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  h_decode (Core.subst_form (fun n => Core.var (S n)) p) = HSyntax.ren S (h_decode p).
Proof. rewrite h_decode_subst. symmetry. apply HSyntax.ren_as_subst. Qed.

Lemma h_decode_subst0 {ff} t (p : @Core.form h_fol_functions h_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  h_decode (Core.subst_form (Core.scons t Core.var) p) =
  HSyntax.subst0 (h_decode_term t) (h_decode p).
Proof.
  rewrite h_decode_subst. unfold HSyntax.subst0. apply HSyntax.subst_ext.
  intros [|n]; reflexivity.
Qed.

Print Assumptions h_decode_language.
Print Assumptions h_decode_subst.

Lemma h_decode_term_bounded n t : Bounded.bounded_t n t ->
  HSyntax.scoped_term n (h_decode_term t) = true.
Proof.
  intro H. induction H as [x Hx|f v Hv IH]; cbn.
  - now apply Nat.ltb_lt.
  - destruct f. rewrite (h_vec1_eta v). cbn. apply IH.
    rewrite (h_vec1_eta v). constructor.
Qed.

Lemma h_decode_bounded {ff} n (p : @Core.form h_fol_functions h_fol_predicates
    Core.FragmentSyntax.frag_operators ff) : Bounded.bounded n p ->
  HSyntax.scoped n (h_decode p) = true.
Proof.
  intro H. induction H as [ff n b v Hv|op ff n p q Hp IHp Hq IHq|
    op ff n p Hp IHp|n]; cbn.
  - rewrite (h_vec2_eta v). cbn. destruct b; cbn; apply andb_true_iff;
      split; apply h_decode_term_bounded; apply Hv;
      rewrite (h_vec2_eta v); [constructor|constructor 2; constructor|
        constructor|constructor 2; constructor].
  - now rewrite IHp, IHq.
  - exact IHp.
  - reflexivity.
Qed.

Lemma h_decode_closed (p : h_fol_formula) : Bounded.closed p ->
  HSyntax.closed (h_decode p) = true.
Proof. apply h_decode_bounded. Qed.

Lemma h_encode_term_bounded n t : HTheory.term_wf HTheory.TH t = true ->
  HSyntax.scoped_term n t = true -> Bounded.bounded_t n (h_encode_term t).
Proof.
  induction t; cbn; intros Hw Hs; try discriminate.
  - constructor. now apply Nat.ltb_lt.
  - constructor. intros u Hu. apply Bounded.In_inv in Hu as [E|Hu]; cbn in *.
    + subst u. apply IHt; [|exact Hs]. now apply andb_true_iff in Hw as [_ Hw].
    + inversion Hu.
Qed.

Lemma h_encode_bounded n p : HTheory.formula_wf HTheory.TH p = true ->
  HSyntax.scoped n p = true -> Bounded.bounded n (h_encode p).
Proof.
  revert n. induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros n Hw Hs; cbn in *; try discriminate.
  - apply andb_true_iff in Hw as [Ht Hu]. apply andb_true_iff in Hs as [Hst Hsu].
    constructor. intros v Hv. apply Bounded.In_inv in Hv as [E|Hv]; cbn in *.
    + subst v. now apply h_encode_term_bounded.
    + apply Bounded.In_inv in Hv as [E|Hv]; cbn in *;
        [subst v; now apply h_encode_term_bounded|inversion Hv].
  - apply andb_true_iff in Hw as [Hrt Hu]. apply andb_true_iff in Hrt as [_ Ht].
    apply andb_true_iff in Hs as [Hst Hsu].
    constructor. intros v Hv. apply Bounded.In_inv in Hv as [E|Hv]; cbn in *.
    + subst v. now apply h_encode_term_bounded.
    + apply Bounded.In_inv in Hv as [E|Hv]; cbn in *;
        [subst v; now apply h_encode_term_bounded|inversion Hv].
  - apply andb_true_iff in Hw as [Hwp Hwq]. apply andb_true_iff in Hs as [Hsp Hsq].
    constructor; [now apply IHp|now apply IHq].
  - constructor; [now apply IHp|constructor].
  - constructor. now apply IHp.
Qed.

Lemma h_encode_closed p : HTheory.formula_wf HTheory.TH p = true ->
  HSyntax.closed p = true -> Bounded.closed (h_encode p).
Proof. apply h_encode_bounded. Qed.

Fixpoint h_normalize (p : HSyntax.formula) : HSyntax.formula :=
  match p with
  | HSyntax.Imp p q => HSyntax.Imp (h_normalize p) (h_normalize q)
  | HSyntax.Not p => HSyntax.Imp (h_normalize p) h_fol_false
  | HSyntax.All p => HSyntax.All (h_normalize p)
  | _ => p
  end.

Lemma h_decode_encode p : HTheory.formula_wf HTheory.TH p = true ->
  h_decode (h_encode p) = h_normalize p.
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    cbn; intro H; try discriminate.
  - apply andb_true_iff in H as [Ht Hu]. now rewrite !h_decode_encode_term.
  - destruct r; cbn in H; try discriminate. apply andb_true_iff in H as [Ht Hu].
    now rewrite !h_decode_encode_term.
  - apply andb_true_iff in H as [Hp Hq]. now rewrite IHp, IHq.
  - now rewrite IHp.
  - now rewrite IHp.
Qed.

Lemma h_normalize_language p : HTheory.formula_wf HTheory.TH p = true ->
  HTheory.formula_wf HTheory.TH (h_normalize p) = true.
Proof. intro H. rewrite <- (h_decode_encode H). apply h_decode_language. Qed.

Print Assumptions h_decode_closed.
Print Assumptions h_encode_closed.
Print Assumptions h_decode_encode.
