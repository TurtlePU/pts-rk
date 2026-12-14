From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.PTS Require Import Syntax Context.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Projection.

Definition descend {L R O : Type} (build : L -> R -> O)
    (a : L) (b : R) width p (left : nat -> option L) (right : nat -> option R) :=
  if p <? width then option_map (fun x => build x b) (left p)
  else option_map (build a) (right (p-width)).

Fixpoint contract {n} (s : Term nat n) (p : nat) : option (Term nat n) :=
  match s with
  | Π a b => match p with 0 => None | S q =>
      descend (@Π nat n) a b (tokens a) q (contract a) (contract b) end
  | lam a b => match p with 0 => None | S q =>
      descend (@lam nat n) a b (tokens a) q (contract a) (contract b) end
  | app f a => match p with
    | 0 => match f with lam _ b => Some (b ◁ a) | _ => None end
    | S q => descend (@app nat n) f a (tokens f) q (contract f) (contract a) end
  | _ => None end.

Lemma contract_sound {n} (s : Term nat n) : forall p t, contract s p = Some t -> marked p s t.
Proof.
  induction s as [n r|n a IH b J|n i|n a IH b J|n f IH a J]; intros [|p] t H;
    try discriminate.
  all: try solve [destruct f; cbn in H; try discriminate; injection H as <-; constructor].
  all: cbn [contract] in H; unfold descend in H;
    match type of H with context[?k <? ?w] => destruct (Nat.ltb_spec0 k w) as [L|R] end.
  all: repeat match type of H with
    | option_map _ ?c = _ => destruct c eqn:E; [injection H as <-|discriminate]
    end.
  all: first [apply pi_left; now apply IH | apply lam_left; now apply IH |
    apply app_left; now apply IH |
    replace p with (tokens a + (p - tokens a)) by lia; constructor; now apply J |
    replace p with (tokens f + (p - tokens f)) by lia; constructor; now apply J].
Qed.

Lemma contract_complete {n p} {s t : Term nat n} : marked p s t -> contract s p = Some t.
Proof.
  induction 1; [reflexivity|..].
  all: cbn [contract]; unfold descend.
  all: match goal with
    | H : marked ?k ?x _ |- context[?k <? tokens ?x] =>
      pose proof (marked_offset H) as L; apply Nat.ltb_lt in L; rewrite L
    | |- context[(?w + ?k) <? ?w] =>
      assert (L : (w+k <? w) = false) by (apply Nat.ltb_ge; lia);
      rewrite L; replace (w+k-w) with k by lia
    end; rewrite IHmarked; reflexivity.
Qed.

Definition same {n} (t u : Term nat n) := if term_equal t u then true else false.
Lemma same_spec {n} (t u : Term nat n) : same t u = true <-> t = u.
Proof. unfold same; destruct (term_equal t u); intuition congruence. Qed.

Fixpoint check_arrows {n} (t : Term nat n) (xs : list (nat * Term nat n)) :=
  match xs with
  | nil => Some t
  | (p,u)::rest => match contract t p with
    | None => None
    | Some v => if same v u then check_arrows u rest else None end
  end.

Lemma arrows_spec {n} (xs : list (nat * Term nat n)) : forall t z,
  check_arrows t xs = Some z <-> follows t xs z.
Proof.
  induction xs as [|[p u] xs IH]; intros t z; simpl; [intuition congruence |].
  destruct (contract t p) as [v|] eqn:C.
  - destruct (same v u) eqn:E.
    + apply same_spec in E; subst; rewrite IH; intuition auto using contract_sound.
    + split; [discriminate|]; intros [M _]; apply contract_complete in M.
      assert (v=u) by congruence; apply same_spec in H; congruence.
  - split; [discriminate|]; intros [M _]; apply contract_complete in M; congruence.
Qed.

Definition check_path_pair {n} (c : certificate n) (a b : Term nat n) :=
  let '(l,r) := c in
  same (start l) a && same (start r) b &&
  match check_arrows a (arrows l), check_arrows b (arrows r) with
  | Some u,Some v => same u v | _,_ => false end.

Lemma path_pair_spec {n} c (a b : Term nat n) :
  check_path_pair c a b = true <-> valid c a b.
Proof.
  destruct c as [l r]; simpl; unfold check_path_pair.
  rewrite !andb_true_iff, !same_spec.
  setoid_rewrite <- arrows_spec.
  destruct (check_arrows a (arrows l)), (check_arrows b (arrows r));
    rewrite ?same_spec; split; intuition (subst; eauto).
  all: repeat match goal with H : ex _ |- _ => destruct H as [? [? ?]] end; congruence.
Qed.

Definition agrees {n} (r : option (Term nat n)) T :=
  match r with Some t => same t T | None => false end.
Definition as_sort {n} (r : option (Term nat n)) :=
  match r with Some (𝓤 i) => Some i | _ => None end.
Lemma agrees_spec {n} r (T : Term nat n) : agrees r T = true <-> r = Some T.
Proof. destruct r; simpl; rewrite ?same_spec; intuition congruence. Qed.
Lemma as_sort_spec {n} (r : option (Term nat n)) i : as_sort r = Some i <-> r = Some (𝓤 i).
Proof. destruct r as [[l| | | |]|]; simpl; intuition congruence. Qed.

(** Reference evaluator on scoped trees. It may materialize substituted
    types. Space and time of this evaluator are separate from the indexed
    word-RAM algorithm in the manuscript. *)
Fixpoint infer {n} (e : explicit n) : Ctx nat n -> option (Term nat n) :=
  match e with
  | variable i => fun G => Some (G !! i)
  | universe _ => fun _ => Some (𝓤 0)
  | product d b => fun G => match as_sort (infer d G), as_sort (infer b (G & erase d)) with
      | Some i,Some j => Some (𝓤 (Nat.max (S i) j)) | _,_ => None end
  | abstraction d B b => fun G => match as_sort (infer d G) with
      | Some _ => if agrees (infer b (G & erase d)) B then Some (Π (erase d) B) else None
      | None => None end
  | application A B f a => fun G => if agrees (infer f G) (Π A B) && agrees (infer a G) A
      then Some (B ◁ erase a) else None
  | cast t d c => fun G => match as_sort (infer d G) with
      | Some _ => if agrees (infer t G) (start (fst c)) && check_path_pair c (start (fst c)) (erase d)
                  then Some (erase d) else None
      | None => None end
  end.

Theorem infer_spec {n} (e : explicit n) : forall G T, infer e G = Some T <-> checks e G T.
Proof.
  induction e; intros G T; cbn [infer checks]; try solve [intuition congruence].
  all: repeat match goal with
    | H : forall _ _, infer ?e _ = _ <-> _ |- _ => setoid_rewrite <- H; clear H
    end.
  all: repeat match goal with
    | |- context[infer ?e ?g = Some (𝓤 _)] => setoid_rewrite <- (@as_sort_spec _ (infer e g))
    end.
  all: repeat match goal with
    | |- context[as_sort ?r] => destruct (as_sort r) eqn:?
    | |- context[agrees ?r ?t] => destruct (agrees r t) eqn:?
    | |- context[check_path_pair ?c ?a ?b] => destruct (check_path_pair c a b) eqn:?
    end; simpl.
  all: repeat match goal with
    | H : agrees _ _ = true |- _ => apply agrees_spec in H
    | H : agrees _ _ = false |- _ =>
      apply (proj2 (Bool.not_true_iff_false _)) in H; rewrite agrees_spec in H
    | H : check_path_pair _ _ _ = true |- _ => apply path_pair_spec in H
    | H : check_path_pair _ _ _ = false |- _ =>
      apply (proj2 (Bool.not_true_iff_false _)) in H; rewrite path_pair_spec in H
    end.
  all: split; intros H; repeat match goal with
    | H : ex _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    end; try discriminate; try congruence; eauto 9.
  all: repeat match goal with H : Some _ = Some _ |- _ => injection H as H; subst end; eauto 9.
Qed.

Definition is_sort {n} (r : option (Term nat n)) :=
  match as_sort r with Some _ => true | None => false end.
Lemma is_sort_spec {n} (r : option (Term nat n)) :
  is_sort r = true <-> exists i, r = Some (𝓤 i).
Proof.
  unfold is_sort; setoid_rewrite <- as_sort_spec; destruct (as_sort r) as [i|].
  - split; [intros _; exists i | intros _]; reflexivity.
  - split; [discriminate | intros [i H]; discriminate].
Qed.

Fixpoint context_ok {n} (D : context n) :=
  match D with empty => true
  | extend G d => context_ok G && is_sort (infer d (erase_context G)) end.
Lemma context_ok_spec {n} (D : context n) : context_ok D = true <-> checked_context D.
Proof.
  induction D; simpl; [tauto |]; rewrite andb_true_iff, IHD, is_sort_spec.
  setoid_rewrite infer_spec; reflexivity.
Qed.

Definition verify {n} (D : context n) (e : explicit n) T :=
  context_ok D && agrees (infer e (erase_context D)) T.
Theorem verify_spec {n} (D : context n) e T : verify D e T = true <-> judgment D e T.
Proof. unfold verify, judgment; now rewrite andb_true_iff, agrees_spec, infer_spec, context_ok_spec. Qed.

Fixpoint verify_file {g} (F : file g) :=
  match F with
  | empty_file => true
  | entry prev c T => verify_file prev &&
      match expand (signature prev) c (fun i => i) with
      | Some e => agrees (infer e (signature prev)) T | None => false end
  end.
Theorem verify_file_spec {g} (F : file g) : verify_file F = true <-> checked_file F.
Proof.
  induction F as [|g F IH c T]; simpl; [tauto |]; rewrite andb_true_iff, IH.
  destruct (expand (signature F) c (fun i => i)) as [e|].
  - rewrite agrees_spec, infer_spec; split.
    + intros [H K]; eauto.
    + intros [H [e' [E K]]]; injection E as <-; auto.
  - split; [intros [_ H]; discriminate | intros [_ [? [H _]]]; discriminate].
Qed.
