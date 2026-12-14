(** Exact EA-signature adapter to the pinned implication/universal FOL fragment.
    Equality is an ordinary binary predicate here; no quotient is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia Vectors.Vector.
From Hw Require Import Syntax Hilbert Theories.
Module EASyntax := Syntax.
Module EATheory := Theories.
From FOL Require Import FragmentSyntax.

Set Implicit Arguments.
Set Printing Depth 10.

Inductive ea_fol_symbol := EAFZero | EAFSucc | EAFExp | EAFAdd | EAFMul.
Definition ea_fol_arity f := match f with EAFZero => 0 | EAFSucc | EAFExp => 1 | _ => 2 end.
Definition ea_fol_functions : Core.funcs_signature :=
  {| Core.syms := ea_fol_symbol; Core.ar_syms := ea_fol_arity |}.
Definition ea_fol_predicates : Core.preds_signature :=
  {| Core.preds := bool; Core.ar_preds := fun _ => 2 |}.
#[local] Existing Instance ea_fol_functions.
#[local] Existing Instance ea_fol_predicates.
Definition ea_fol_term := @Core.term ea_fol_functions.
Definition ea_fol_formula := @Core.form ea_fol_functions ea_fol_predicates
  Core.FragmentSyntax.frag_operators Core.falsity_on.

Definition ea_fol_false : EASyntax.formula :=
  EASyntax.Not (EASyntax.All (EASyntax.Eq (EASyntax.Var 0) (EASyntax.Var 0))).

Definition ea_vec1 {A} (x : A) : Vector.t A 1 :=
  Vector.cons A x 0 (Vector.nil A).
Definition ea_vec2 {A} (x y : A) : Vector.t A 2 :=
  Vector.cons A x 1 (ea_vec1 y).

Fixpoint ea_decode_term (t : ea_fol_term) : EASyntax.term :=
  match t with
  | Core.var n => EASyntax.Var n
  | Core.func f v =>
      (match f as g return Vector.t ea_fol_term (ea_fol_arity g) -> EASyntax.term with
       | EAFZero => fun _ => EASyntax.Fn0 0
       | EAFSucc => fun v => EASyntax.Fn1 0 (Vector.hd (Vector.map ea_decode_term v))
       | EAFExp => fun v => EASyntax.Fn1 1 (Vector.hd (Vector.map ea_decode_term v))
       | EAFAdd => fun v => let w := Vector.map ea_decode_term v in
           EASyntax.Fn2 0 (Vector.hd w) (Vector.hd (Vector.tl w))
       | EAFMul => fun v => let w := Vector.map ea_decode_term v in
           EASyntax.Fn2 1 (Vector.hd w) (Vector.hd (Vector.tl w))
       end) v
  end.

Fixpoint ea_encode_term (t : EASyntax.term) : ea_fol_term :=
  match t with
  | EASyntax.Var n => Core.var n
  | EASyntax.Fn0 _ => Core.func EAFZero (Vector.nil _)
  | EASyntax.Fn1 f t => if Nat.eqb f 0 then Core.func EAFSucc (ea_vec1 (ea_encode_term t))
       else Core.func EAFExp (ea_vec1 (ea_encode_term t))
  | EASyntax.Fn2 f t u => if Nat.eqb f 0 then Core.func EAFAdd (ea_vec2 (ea_encode_term t) (ea_encode_term u))
       else Core.func EAFMul (ea_vec2 (ea_encode_term t) (ea_encode_term u))
  end.

Fixpoint ea_decode {ff} (p : @Core.form ea_fol_functions ea_fol_predicates
    Core.FragmentSyntax.frag_operators ff) : EASyntax.formula :=
  match p with
  | Core.falsity => ea_fol_false
  | Core.atom b v =>
      let w := Vector.map ea_decode_term v in
      if b then EASyntax.Eq (Vector.hd w) (Vector.hd (Vector.tl w))
      else EASyntax.Rel2 0 (Vector.hd w) (Vector.hd (Vector.tl w))
  | Core.bin _ p q => EASyntax.Imp (ea_decode p) (ea_decode q)
  | Core.quant _ p => EASyntax.All (ea_decode p)
  end.

Fixpoint ea_encode (p : EASyntax.formula) : ea_fol_formula :=
  match p with
  | EASyntax.Eq t u => Core.atom true (ea_vec2 (ea_encode_term t) (ea_encode_term u))
  | EASyntax.Rel2 _ t u => Core.atom false (ea_vec2 (ea_encode_term t) (ea_encode_term u))
  | EASyntax.Imp p q => Core.bin Core.FragmentSyntax.Impl (ea_encode p) (ea_encode q)
  | EASyntax.Not p => Core.bin Core.FragmentSyntax.Impl (ea_encode p) Core.falsity
  | EASyntax.All p => Core.quant Core.FragmentSyntax.All (ea_encode p)
  | _ => Core.falsity
  end.

Lemma ea_vec1_eta {A} (v : Vector.t A 1) : v = ea_vec1 (Vector.hd v).
Proof.
  refine (Vector.caseS' v (fun v => v = ea_vec1 (Vector.hd v)) _).
  intros x w. exact (Vector.case0
    (fun w => Vector.cons A x 0 w = ea_vec1 x) eq_refl w).
Qed.

Lemma ea_vec2_eta {A} (v : Vector.t A 2) :
  v = ea_vec2 (Vector.hd v) (Vector.hd (Vector.tl v)).
Proof.
  refine (Vector.caseS' v (fun v => v = ea_vec2 (Vector.hd v)
    (Vector.hd (Vector.tl v))) _).
  intros x w. unfold ea_vec2. cbn. now rewrite <- ea_vec1_eta.
Qed.

Lemma ea_decode_term_language t : EATheory.term_wf EATheory.TEA (ea_decode_term t) = true.
Proof.
  induction t as [n|f v IH] using Core.term_ind; cbn; [reflexivity|].
  destruct f; cbn; try reflexivity.
  - rewrite (ea_vec1_eta v). cbn. apply IH. rewrite (ea_vec1_eta v). constructor.
  - rewrite (ea_vec1_eta v). cbn. apply IH. rewrite (ea_vec1_eta v). constructor.
  - rewrite (ea_vec2_eta v). cbn. apply andb_true_iff; split; apply IH;
      rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor].
  - rewrite (ea_vec2_eta v). cbn. apply andb_true_iff; split; apply IH;
      rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor].
Qed.

Lemma ea_decode_language {ff} (p : @Core.form ea_fol_functions ea_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  EATheory.formula_wf EATheory.TEA (ea_decode p) = true.
Proof.
  induction p as [|flag b v|flag op p IHp q IHq|flag op p IHp]; cbn.
  - reflexivity.
  - rewrite (ea_vec2_eta v). cbn. destruct b; cbn;
      now rewrite !ea_decode_term_language.
  - now rewrite IHp, IHq.
  - exact IHp.
Qed.

Lemma ea_decode_encode_term t : EATheory.term_wf EATheory.TEA t = true ->
  ea_decode_term (ea_encode_term t) = t.
Proof.
  induction t; cbn; intro H; [reflexivity| | |].
  - destruct n; cbn in H; [reflexivity|discriminate].
  - destruct n as [|[|n]]; cbn in H |- *; try discriminate; f_equal; now apply IHt.
  - destruct n as [|[|n]]; cbn in H |- *; try discriminate;
      apply andb_true_iff in H as [Ht Hu]; f_equal; [now apply IHt1|now apply IHt2|now apply IHt1|now apply IHt2].
Qed.

Lemma ea_decode_term_subst sigma t :
  ea_decode_term (Core.subst_term sigma t) =
  EASyntax.subst_term (fun n => ea_decode_term (sigma n)) (ea_decode_term t).
Proof.
  induction t as [n|f v IH] using Core.term_ind; cbn; [reflexivity|].
  destruct f; cbn; try reflexivity.
  - rewrite (ea_vec1_eta v). cbn. f_equal. apply IH. rewrite (ea_vec1_eta v). constructor.
  - rewrite (ea_vec1_eta v). cbn. f_equal. apply IH. rewrite (ea_vec1_eta v). constructor.
  - rewrite (ea_vec2_eta v). cbn. f_equal; apply IH;
      rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor].
  - rewrite (ea_vec2_eta v). cbn. f_equal; apply IH;
      rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor].
Qed.

Lemma ea_decode_term_shift t :
  ea_decode_term (Core.subst_term (fun n => Core.var (S n)) t) =
  EASyntax.ren_term S (ea_decode_term t).
Proof. rewrite ea_decode_term_subst. symmetry. apply EASyntax.ren_term_as_subst. Qed.

Lemma ea_decode_subst {ff} sigma (p : @Core.form ea_fol_functions ea_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  ea_decode (Core.subst_form sigma p) =
  EASyntax.subst (fun n => ea_decode_term (sigma n)) (ea_decode p).
Proof.
  revert sigma. induction p as [|flag b v|flag op p IHp q IHq|flag op p IHp]; intro sigma; cbn.
  - reflexivity.
  - rewrite (ea_vec2_eta v). cbn. rewrite !ea_decode_term_subst.
    destruct b; reflexivity.
  - now rewrite IHp, IHq.
  - rewrite IHp. f_equal. apply EASyntax.subst_ext.
    intros [|n]; cbn [Core.up Core.scons Core.funcomp EASyntax.up_subst];
      [reflexivity|apply ea_decode_term_shift].
Qed.

Lemma ea_decode_shift {ff} (p : @Core.form ea_fol_functions ea_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  ea_decode (Core.subst_form (fun n => Core.var (S n)) p) = EASyntax.ren S (ea_decode p).
Proof. rewrite ea_decode_subst. symmetry. apply EASyntax.ren_as_subst. Qed.

Lemma ea_decode_subst0 {ff} t (p : @Core.form ea_fol_functions ea_fol_predicates
    Core.FragmentSyntax.frag_operators ff) :
  ea_decode (Core.subst_form (Core.scons t Core.var) p) =
  EASyntax.subst0 (ea_decode_term t) (ea_decode p).
Proof.
  rewrite ea_decode_subst. unfold EASyntax.subst0. apply EASyntax.subst_ext.
  intros [|n]; reflexivity.
Qed.

Print Assumptions ea_decode_language.
Print Assumptions ea_decode_subst.

Lemma ea_decode_term_bounded n t : Bounded.bounded_t n t ->
  EASyntax.scoped_term n (ea_decode_term t) = true.
Proof.
  intro H. induction H as [x Hx|f v Hv IH]; cbn.
  - now apply Nat.ltb_lt.
  - destruct f; cbn; try reflexivity.
    + rewrite (ea_vec1_eta v). cbn. apply IH. rewrite (ea_vec1_eta v). constructor.
    + rewrite (ea_vec1_eta v). cbn. apply IH. rewrite (ea_vec1_eta v). constructor.
    + rewrite (ea_vec2_eta v). cbn. apply andb_true_iff; split; apply IH;
        rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor].
    + rewrite (ea_vec2_eta v). cbn. apply andb_true_iff; split; apply IH;
        rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor].
Qed.

Lemma ea_decode_bounded {ff} n (p : @Core.form ea_fol_functions ea_fol_predicates
    Core.FragmentSyntax.frag_operators ff) : Bounded.bounded n p ->
  EASyntax.scoped n (ea_decode p) = true.
Proof.
  intro H. induction H as [ff n b v Hv|op ff n p q Hp IHp Hq IHq|
    op ff n p Hp IHp|n]; cbn.
  - rewrite (ea_vec2_eta v). cbn. destruct b; cbn; apply andb_true_iff;
      split; apply ea_decode_term_bounded; apply Hv;
      rewrite (ea_vec2_eta v); [constructor|constructor 2; constructor|
        constructor|constructor 2; constructor].
  - now rewrite IHp, IHq.
  - exact IHp.
  - reflexivity.
Qed.

Lemma ea_decode_closed (p : ea_fol_formula) : Bounded.closed p ->
  EASyntax.closed (ea_decode p) = true.
Proof. apply ea_decode_bounded. Qed.

Lemma ea_encode_term_bounded n t : EATheory.term_wf EATheory.TEA t = true ->
  EASyntax.scoped_term n t = true -> Bounded.bounded_t n (ea_encode_term t).
Proof.
  induction t; cbn; intros Hw Hs.
  - constructor. now apply Nat.ltb_lt.
  - constructor. intros u Hu. inversion Hu.
  - destruct (Nat.eqb n0 0); constructor; intros u Hu;
      apply Bounded.In_inv in Hu as [E|Hu]; cbn in *;
      [subst u; apply IHt; [now apply andb_true_iff in Hw as [_ Hw]|exact Hs]
      |inversion Hu
      |subst u; apply IHt; [now apply andb_true_iff in Hw as [_ Hw]|exact Hs]
      |inversion Hu].
  - apply andb_true_iff in Hw as [Hw Hu]. apply andb_true_iff in Hw as [_ Ht].
    apply andb_true_iff in Hs as [Hst Hsu].
    destruct (Nat.eqb n0 0); constructor; intros u Hu';
      apply Bounded.In_inv in Hu' as [E|Hu']; cbn in *;
      try (subst u; now apply IHt1);
      apply Bounded.In_inv in Hu' as [E|Hu']; cbn in *;
      [subst u; now apply IHt2|inversion Hu'|subst u; now apply IHt2|inversion Hu'].
Qed.

Lemma ea_encode_bounded n p : EATheory.formula_wf EATheory.TEA p = true ->
  EASyntax.scoped n p = true -> Bounded.bounded n (ea_encode p).
Proof.
  revert n. induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros n Hw Hs; cbn in *; try discriminate.
  - apply andb_true_iff in Hw as [Ht Hu]. apply andb_true_iff in Hs as [Hst Hsu].
    constructor. intros v Hv. apply Bounded.In_inv in Hv as [E|Hv]; cbn in *.
    + subst v. now apply ea_encode_term_bounded.
    + apply Bounded.In_inv in Hv as [E|Hv]; cbn in *;
        [subst v; now apply ea_encode_term_bounded|inversion Hv].
  - apply andb_true_iff in Hw as [Hrt Hu]. apply andb_true_iff in Hrt as [_ Ht].
    apply andb_true_iff in Hs as [Hst Hsu].
    constructor. intros v Hv. apply Bounded.In_inv in Hv as [E|Hv]; cbn in *.
    + subst v. now apply ea_encode_term_bounded.
    + apply Bounded.In_inv in Hv as [E|Hv]; cbn in *;
        [subst v; now apply ea_encode_term_bounded|inversion Hv].
  - apply andb_true_iff in Hw as [Hwp Hwq]. apply andb_true_iff in Hs as [Hsp Hsq].
    constructor; [now apply IHp|now apply IHq].
  - constructor; [now apply IHp|constructor].
  - constructor. now apply IHp.
Qed.

Lemma ea_encode_closed p : EATheory.formula_wf EATheory.TEA p = true ->
  EASyntax.closed p = true -> Bounded.closed (ea_encode p).
Proof. apply ea_encode_bounded. Qed.

Fixpoint ea_normalize (p : EASyntax.formula) : EASyntax.formula :=
  match p with
  | EASyntax.Imp p q => EASyntax.Imp (ea_normalize p) (ea_normalize q)
  | EASyntax.Not p => EASyntax.Imp (ea_normalize p) ea_fol_false
  | EASyntax.All p => EASyntax.All (ea_normalize p)
  | _ => p
  end.

Lemma ea_decode_encode p : EATheory.formula_wf EATheory.TEA p = true ->
  ea_decode (ea_encode p) = ea_normalize p.
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    cbn; intro H; try discriminate.
  - apply andb_true_iff in H as [Ht Hu]. now rewrite !ea_decode_encode_term.
  - destruct r; cbn in H; try discriminate. apply andb_true_iff in H as [Ht Hu].
    now rewrite !ea_decode_encode_term.
  - apply andb_true_iff in H as [Hp Hq]. now rewrite IHp, IHq.
  - now rewrite IHp.
  - now rewrite IHp.
Qed.

Lemma ea_normalize_language p : EATheory.formula_wf EATheory.TEA p = true ->
  EATheory.formula_wf EATheory.TEA (ea_normalize p) = true.
Proof. intro H. rewrite <- (ea_decode_encode H). apply ea_decode_language. Qed.

Print Assumptions ea_decode_closed.
Print Assumptions ea_encode_closed.
Print Assumptions ea_decode_encode.
