(* Computational Hilbert proof certificates.  All indices are zero-based
   positions in the chronological list of strictly earlier proof lines. *)
From Stdlib Require Import List Bool Arith Lia.
From Hw Require Import Syntax.
Import ListNotations.
Set Implicit Arguments.

Inductive justification (tag : Type) : Type :=
| Ax : tag -> justification tag
| MP : nat -> nat -> justification tag
| Gen : nat -> justification tag.
Arguments Ax {tag} _.
Arguments MP {tag} _ _.
Arguments Gen {tag} _.

Record line (tag : Type) : Type := Line {
  claim : formula;
  reason : justification tag
}.
Arguments Line {tag} _ _.
Arguments claim {tag} _.
Arguments reason {tag} _.
Definition proof_data (tag : Type) : Type := list (line tag).

Definition check_line {tag : Type}
    (axiom_formula : tag -> option formula)
    (previous : list formula) (l : line tag) : bool :=
  match reason l with
  | Ax a =>
      match axiom_formula a with
      | Some p => formula_eqb p (claim l)
      | None => false
      end
  | MP i j =>
      match nth_error previous i, nth_error previous j with
      | Some (Imp p q), Some p' =>
          formula_eqb p p' && formula_eqb q (claim l)
      | _, _ => false
      end
  | Gen i =>
      match nth_error previous i with
      | Some p => formula_eqb (All p) (claim l)
      | None => false
      end
  end.

Fixpoint check_lines {tag : Type}
    (axiom_formula : tag -> option formula)
    (previous : list formula) (cert : proof_data tag) : bool :=
  match cert with
  | [] => true
  | l :: rest =>
      check_line axiom_formula previous l &&
      check_lines axiom_formula (previous ++ [claim l]) rest
  end.

Definition last_claim {tag : Type} (cert : proof_data tag) : option formula :=
  nth_error (map claim cert) (length cert - 1).

Definition check {tag : Type}
    (axiom_formula : tag -> option formula)
    (cert : proof_data tag) (target : formula) : bool :=
  check_lines axiom_formula [] cert &&
  match last_claim cert with
  | Some p => formula_eqb p target
  | None => false
  end.

(* This is syntactic theoremhood in the specified, parameterized Hilbert
   calculus.  The axiom constructor must carry an actual accepted tag. *)
Inductive derives {tag : Type}
    (axiom_formula : tag -> option formula) : formula -> Prop :=
| D_Ax : forall a p, axiom_formula a = Some p -> derives axiom_formula p
| D_MP : forall p q,
    derives axiom_formula (Imp p q) ->
    derives axiom_formula p -> derives axiom_formula q
| D_Gen : forall p,
    derives axiom_formula p -> derives axiom_formula (All p).
Arguments D_Ax {tag axiom_formula} _ {p} _.
Arguments D_MP {tag axiom_formula p q} _ _.
Arguments D_Gen {tag axiom_formula p} _.

Record Checked {tag : Type} (axiom_formula : tag -> option formula)
    (target : formula) : Type := {
  certificate : proof_data tag;
  certificate_ok : check axiom_formula certificate target = true
}.
Arguments certificate {tag axiom_formula target} _.
Arguments certificate_ok {tag axiom_formula target} _.

Lemma eqb_refl (p : formula) : formula_eqb p p = true.
Proof. apply formula_eqb_eq. reflexivity. Qed.

Lemma forall_nth_error {X : Type} (P : X -> Prop) (xs : list X) n x :
  Forall P xs -> nth_error xs n = Some x -> P x.
Proof.
  intros H. revert n x.
  induction H as [|a xs Ha Hxs IH]; intros [|n] x E;
    cbn in E; try discriminate.
  - inversion E; subst; exact Ha.
  - eapply IH; exact E.
Qed.

Lemma check_line_sound {tag : Type} (af : tag -> option formula) previous l :
  Forall (derives af) previous ->
  check_line af previous l = true -> derives af (claim l).
Proof.
  intros Hprev. destruct l as [c why]. destruct why as [a|i j|i]; cbn.
  - destruct (af a) as [p|] eqn:E; cbn; try discriminate.
    intro H. apply formula_eqb_eq in H. subst c. exact (D_Ax a E).
  - destruct (nth_error previous i) as [f|] eqn:Ei; try discriminate.
    destruct f; try discriminate.
    destruct (nth_error previous j) as [p|] eqn:Ej; try discriminate.
    intro H. apply andb_true_iff in H. destruct H as [Hp Hq].
    apply formula_eqb_eq in Hp. apply formula_eqb_eq in Hq.
    subst p c. eapply D_MP.
    + eapply forall_nth_error; eassumption.
    + eapply forall_nth_error; eassumption.
  - destruct (nth_error previous i) as [p|] eqn:E; try discriminate.
    intro H. apply formula_eqb_eq in H. subst c. apply D_Gen.
    eapply forall_nth_error; eassumption.
Qed.

Lemma check_lines_sound {tag : Type} (af : tag -> option formula) previous cert :
  Forall (derives af) previous ->
  check_lines af previous cert = true ->
  Forall (derives af) (map claim cert).
Proof.
  revert previous. induction cert as [|l rest IH]; intros previous Hprev H;
    cbn in *.
  - constructor.
  - apply andb_true_iff in H. destruct H as [Hl Hr].
    assert (Hd : derives af (claim l)) by
      (eapply check_line_sound; eassumption).
    constructor; [exact Hd|]. apply IH with (previous ++ [claim l]); [|exact Hr].
    apply Forall_app. split; [exact Hprev|]. constructor; [exact Hd|constructor].
Qed.

Theorem check_sound {tag : Type} (af : tag -> option formula) cert target :
  check af cert target = true -> derives af target.
Proof.
  unfold check. rewrite andb_true_iff. intros [Hcert Hlast].
  unfold last_claim in Hlast.
  destruct (nth_error (map claim cert) (length cert - 1)) as [p|] eqn:E;
    try discriminate.
  apply formula_eqb_eq in Hlast. subst target.
  eapply forall_nth_error; [|exact E].
  eapply check_lines_sound; [constructor|exact Hcert].
Qed.

Lemma check_valid {tag : Type} (af : tag -> option formula) cert target :
  check af cert target = true -> check_lines af [] cert = true.
Proof. unfold check. rewrite andb_true_iff. tauto. Qed.

Lemma check_last {tag : Type} (af : tag -> option formula) cert target :
  check af cert target = true -> last_claim cert = Some target.
Proof.
  unfold check. rewrite andb_true_iff. intros [_ H].
  destruct (last_claim cert) as [p|] eqn:E; try discriminate.
  apply formula_eqb_eq in H. subst. reflexivity.
Qed.

Lemma check_nonempty {tag : Type} (af : tag -> option formula) cert target :
  check af cert target = true -> cert <> [].
Proof. destruct cert; [discriminate|congruence]. Qed.

Lemma check_intro {tag : Type} (af : tag -> option formula) cert target :
  check_lines af [] cert = true ->
  last_claim cert = Some target -> check af cert target = true.
Proof. intros Hv Hl. unfold check. rewrite Hv, Hl, eqb_refl. reflexivity. Qed.

(* Reference transport is explicit and computational.  Prefixing k proved
   lines adds k to every reference; an axiom tag is left unchanged. *)
Definition shift_justification {tag : Type} k (why : justification tag) :=
  match why with
  | Ax a => Ax a
  | MP i j => MP (k + i) (k + j)
  | Gen i => Gen (k + i)
  end.
Definition shift_line {tag : Type} k (l : line tag) : line tag :=
  Line (claim l) (shift_justification k (reason l)).
Definition append_proofs {tag : Type} (left right : proof_data tag) :=
  left ++ map (shift_line (length left)) right.

Lemma nth_error_app_offset {X : Type} (prefix xs : list X) i :
  nth_error (prefix ++ xs) (length prefix + i) = nth_error xs i.
Proof. induction prefix as [|a prefix IH]; cbn; [reflexivity|exact IH]. Qed.

Lemma shift_line_claim {tag : Type} k (l : line tag) :
  claim (shift_line k l) = claim l.
Proof. reflexivity. Qed.

Lemma map_shift_claim {tag : Type} k (cert : proof_data tag) :
  map claim (map (shift_line k) cert) = map claim cert.
Proof. rewrite map_map. apply map_ext. intros l. reflexivity. Qed.

Lemma check_line_shift {tag : Type} (af : tag -> option formula)
    prefix previous l :
  check_line af (prefix ++ previous) (shift_line (length prefix) l) =
  check_line af previous l.
Proof.
  destruct l as [c why]. destruct why; cbn;
    rewrite ?nth_error_app_offset; reflexivity.
Qed.

Lemma check_lines_shift {tag : Type} (af : tag -> option formula)
    prefix previous cert :
  check_lines af (prefix ++ previous)
    (map (shift_line (length prefix)) cert) = check_lines af previous cert.
Proof.
  revert previous. induction cert as [|l rest IH]; intro previous; cbn.
  - reflexivity.
  - rewrite check_line_shift. cbn. rewrite <- app_assoc. rewrite IH. reflexivity.
Qed.

Lemma check_lines_append {tag : Type} (af : tag -> option formula)
    previous left right :
  check_lines af previous (left ++ right) =
  check_lines af previous left &&
  check_lines af (previous ++ map claim left) right.
Proof.
  revert previous. induction left as [|l rest IH]; intro previous; cbn.
  - rewrite app_nil_r. reflexivity.
  - rewrite IH. rewrite <- app_assoc. cbn. apply andb_assoc.
Qed.

Lemma append_proofs_claims {tag : Type} (left right : proof_data tag) :
  map claim (append_proofs left right) = map claim left ++ map claim right.
Proof. unfold append_proofs. rewrite map_app, map_shift_claim. reflexivity. Qed.

Lemma append_proofs_length {tag : Type} (left right : proof_data tag) :
  length (append_proofs left right) = length left + length right.
Proof. unfold append_proofs. rewrite length_app, length_map. reflexivity. Qed.

Lemma check_lines_append_proofs {tag : Type} (af : tag -> option formula)
    left right :
  check_lines af [] (append_proofs left right) =
  check_lines af [] left && check_lines af [] right.
Proof.
  unfold append_proofs. rewrite check_lines_append. cbn.
  replace (length left) with (length (map claim left)) by apply length_map.
  replace (map claim left) with (map claim left ++ []) at 1 by apply app_nil_r.
  rewrite check_lines_shift. reflexivity.
Qed.

Lemma last_claim_snoc {tag : Type} (cert : proof_data tag) l :
  last_claim (cert ++ [l]) = Some (claim l).
Proof.
  unfold last_claim. rewrite map_app, length_app. cbn.
  replace (length cert + 1 - 1) with (length cert) by lia.
  rewrite nth_error_app2 by (rewrite length_map; lia).
  rewrite length_map, Nat.sub_diag. reflexivity.
Qed.

Definition ax_certificate {tag : Type} (a : tag) (p : formula) : proof_data tag :=
  [Line p (Ax a)].
Definition gen_certificate {tag : Type} (cert : proof_data tag) (p : formula) :=
  cert ++ [Line (All p) (Gen (length cert - 1))].
Definition mp_certificate {tag : Type} (implication premise : proof_data tag)
    (conclusion : formula) : proof_data tag :=
  append_proofs implication premise ++
  [Line conclusion
    (MP (length implication - 1) (length implication + (length premise - 1)))].

Lemma check_ax {tag : Type} (af : tag -> option formula) a p :
  af a = Some p -> check af (ax_certificate a p) p = true.
Proof. intro H. unfold check, ax_certificate, last_claim. cbn. rewrite H, eqb_refl. reflexivity. Qed.

Lemma check_gen {tag : Type} (af : tag -> option formula) cert p :
  check af cert p = true -> check af (gen_certificate cert p) (All p) = true.
Proof.
  intro H. apply check_intro.
  - unfold gen_certificate. rewrite check_lines_append. cbn.
    rewrite (check_valid af cert p H). cbn.
    change (match last_claim cert with
            | Some p' => formula_eqb (All p') (All p)
            | None => false
            end && true = true).
    rewrite (check_last af cert p H), eqb_refl. reflexivity.
  - unfold gen_certificate. apply last_claim_snoc.
Qed.

Lemma check_mp {tag : Type} (af : tag -> option formula) implication premise p q :
  check af implication (Imp p q) = true -> check af premise p = true ->
  check af (mp_certificate implication premise q) q = true.
Proof.
  intros Hi Hp. apply check_intro.
  - unfold mp_certificate. rewrite check_lines_append. cbn.
    rewrite check_lines_append_proofs, (check_valid af implication (Imp p q) Hi), (check_valid af premise p Hp). cbn.
    rewrite append_proofs_claims.
    assert (Ei : nth_error (map claim implication ++ map claim premise)
        (length implication - 1) = Some (Imp p q)).
    { rewrite nth_error_app1.
      - exact (check_last af implication (Imp p q) Hi).
      - rewrite length_map. assert (Hne := @check_nonempty tag af implication (Imp p q) Hi).
        destruct implication; cbn in *; [contradiction|lia]. }
    assert (Ep : nth_error (map claim implication ++ map claim premise)
        (length implication + (length premise - 1)) = Some p).
    { replace (length implication + (length premise - 1)) with
        (length (map claim implication) + (length premise - 1)) by
        (rewrite length_map; reflexivity).
      rewrite nth_error_app_offset. exact (check_last af premise p Hp). }
    unfold check_line. cbn. rewrite Ei, Ep, !eqb_refl. reflexivity.
  - unfold mp_certificate. apply last_claim_snoc.
Qed.

(* Completeness is about finite certificates, not semantic completeness of
   first-order logic.  The proof uses the explicit reference-shifting builders. *)
Theorem check_complete {tag : Type} (af : tag -> option formula) target :
  derives af target -> exists cert, check af cert target = true.
Proof.
  intro H. induction H as [a p Ha|p q Hi IHi Hp IHp|p Hp IHp].
  - exists (ax_certificate a p). apply check_ax. exact Ha.
  - destruct IHi as [ci Hci]. destruct IHp as [cp Hcp].
    exists (mp_certificate ci cp q). eapply check_mp; eassumption.
  - destruct IHp as [cp Hcp]. exists (gen_certificate cp p).
    apply check_gen. exact Hcp.
Qed.

Corollary checked_derives {tag : Type} (af : tag -> option formula) target :
  Checked af target -> derives af target.
Proof. intro c. eapply check_sound. exact (certificate_ok c). Qed.

Theorem checker_correct {tag : Type} (af : tag -> option formula) target :
  derives af target <-> exists cert, check af cert target = true.
Proof.
  split; [apply check_complete|]. intros [cert H]. eapply check_sound. exact H.
Qed.
