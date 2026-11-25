(** Fixed-depth occurrence reconstruction for the resource duplication frame.
    Only constructor/list wrappers are inspected. The three extracted proof
    subtrees remain opaque, even when they themselves encode redexes. No
    resource validity, source typing, or successful normalization is a field. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourcePaths.
Import ListNotations.

Module ResourceOccurrenceRaw.
Module P := ResourcePaths.ResourcePaths.

Definition nil_code := Atom GEmpty.
Definition cons_code d ds := Pair (Atom GExtend) (Pair d ds).
Definition singleton d := cons_code d nil_code.
Definition two d e := cons_code d (singleton e).
Definition variable A := Pair (Atom CVar) A.
Definition abstraction d := Pair (Atom CAbstraction) d.
Definition application f ds := Pair (Atom CApplication) (Pair f ds).
Definition output k d1 d2 := application (application k (singleton d1)) (singleton d2).
Definition input A B k d1 d2 :=
  application
    (abstraction (application (application k (singleton (variable A)))
                             (singleton (variable B))))
    (two d1 d2).

Definition app_view c : option (code * code) :=
  match c with Pair (Atom CApplication) (Pair f ds) => Some (f,ds) | _ => None end.
Definition singleton_view c : option code :=
  match c with Pair (Atom GExtend) (Pair d (Atom GEmpty)) => Some d | _ => None end.
Definition two_view c : option (code * code) :=
  match c with
  | Pair (Atom GExtend) (Pair d ds) =>
      match singleton_view ds with Some e => Some (d,e) | None => None end
  | _ => None
  end.
Definition abs_view c : option code :=
  match c with Pair (Atom CAbstraction) d => Some d | _ => None end.
Definition var_view c : option code :=
  match c with Pair (Atom CVar) A => Some A | _ => None end.

Lemma app_view_exact c f ds : app_view c = Some (f,ds) <-> c = application f ds.
Proof.
  split; [|intro H; subst; reflexivity].
  destruct c as [t|h b]; [discriminate|].
  destruct h as [t|h1 h2]; [|discriminate].
  destruct t; try discriminate; destruct b; try discriminate.
  intro H; inversion H; reflexivity.
Qed.
Lemma singleton_view_exact c d : singleton_view c = Some d <-> c = singleton d.
Proof.
  split; [|intro H; subst; reflexivity].
  destruct c as [t|h b]; [discriminate|].
  destruct h as [t|h1 h2]; [|discriminate].
  destruct t; try discriminate; destruct b as [t|d' e]; [discriminate|].
  destruct e as [t|e1 e2]; [|discriminate]; destruct t; try discriminate.
  intro H; inversion H; reflexivity.
Qed.
Lemma abs_view_exact c d : abs_view c = Some d <-> c = abstraction d.
Proof.
  split; [|intro H; subst; reflexivity].
  destruct c as [t|h b]; [discriminate|].
  destruct h as [t|h1 h2]; [|discriminate]; destruct t; try discriminate.
  intro H; inversion H; reflexivity.
Qed.
Lemma var_view_exact c A : var_view c = Some A <-> c = variable A.
Proof.
  split; [|intro H; subst; reflexivity].
  destruct c as [t|h b]; [discriminate|].
  destruct h as [t|h1 h2]; [|discriminate]; destruct t; try discriminate.
  intro H; inversion H; reflexivity.
Qed.
Lemma two_view_exact c d e : two_view c = Some (d,e) <-> c = two d e.
Proof.
  split; [|intro H; subst; reflexivity].
  destruct c as [t|h b]; [discriminate|].
  destruct h as [t|h1 h2]; [|discriminate]; destruct t; try discriminate.
  destruct b as [t|d' ds]; [discriminate|]; cbn [two_view].
  destruct (singleton_view ds) as [e'|] eqn:E; [|discriminate].
  intro H; inversion H; subst; apply singleton_view_exact in E; subst; reflexivity.
Qed.

Definition split_output c : option (code * code * code) :=
  match app_view c with
  | Some (f,ys) =>
    match app_view f, singleton_view ys with
    | Some (k,xs), Some d2 =>
      match singleton_view xs with Some d1 => Some (k,d1,d2) | None => None end
    | _,_ => None
    end
  | None => None
  end.
Theorem split_output_exact c k d1 d2 :
  split_output c = Some (k,d1,d2) <-> c = output k d1 d2.
Proof.
  split; [|intro H; subst; reflexivity].
  unfold split_output.
  destruct (app_view c) as [[f ys]|] eqn:E0; [|discriminate].
  destruct (app_view f) as [[h xs]|] eqn:E1; [|discriminate].
  destruct (singleton_view ys) as [y|] eqn:E2; [|discriminate].
  destruct (singleton_view xs) as [x|] eqn:E3; [|discriminate].
  intro H; inversion H; subst.
  apply app_view_exact in E0; apply app_view_exact in E1.
  apply singleton_view_exact in E2; apply singleton_view_exact in E3.
  subst; reflexivity.
Qed.
Theorem split_output_failure c :
  split_output c = None <-> forall k d1 d2, c <> output k d1 d2.
Proof.
  split.
  - intros H k d1 d2 E; subst; discriminate.
  - intro H; destruct (split_output c) as [[[k d1] d2]|] eqn:E; [|reflexivity].
    apply split_output_exact in E; exfalso; eapply H; exact E.
Qed.
Theorem split_output_total c :
  split_output c = None \/ exists k d1 d2, split_output c = Some (k,d1,d2).
Proof. destruct (split_output c) as [[[k d1] d2]|]; [right; eauto|left; reflexivity]. Qed.

Definition first_origin : P.path := [P.Right;P.Left;P.Right;P.Right;P.Right;P.Left].
Definition second_origin : P.path := [P.Right;P.Right;P.Right;P.Left].
Theorem output_origins k d1 d2 :
  P.lookup first_origin (output k d1 d2) = Some d1 /\
  P.lookup second_origin (output k d1 d2) = Some d2.
Proof. split; reflexivity. Qed.
Theorem origins_disjoint : forall p q, first_origin ++ p <> second_origin ++ q.
Proof. intros p q; discriminate. Qed.
Theorem extracted_origins c k d1 d2 : split_output c = Some (k,d1,d2) ->
  P.lookup first_origin c = Some d1 /\ P.lookup second_origin c = Some d2.
Proof. intro H; apply split_output_exact in H; subst; apply output_origins. Qed.

Definition expand A B c : option code :=
  match split_output c with Some (k,d1,d2) => Some (input A B k d1 d2) | None => None end.
Theorem expand_output A B k d1 d2 :
  expand A B (output k d1 d2) = Some (input A B k d1 d2).
Proof. reflexivity. Qed.

Definition split_input c : option (code * code * code * code * code) :=
  match app_view c with
  | Some (f,ds) =>
    match abs_view f, two_view ds with
    | Some body, Some (d1,d2) =>
      match split_output body with
      | Some (k,v1,v2) =>
        match var_view v1, var_view v2 with
        | Some A, Some B => Some (A,B,k,d1,d2)
        | _,_ => None
        end
      | None => None
      end
    | _,_ => None
    end
  | None => None
  end.
Theorem split_input_exact c A B k d1 d2 :
  split_input c = Some (A,B,k,d1,d2) <-> c = input A B k d1 d2.
Proof.
  split; [|intro H; subst; reflexivity].
  unfold split_input.
  destruct (app_view c) as [[f ds]|] eqn:E0; [|discriminate].
  destruct (abs_view f) as [body|] eqn:E1; [|discriminate].
  destruct (two_view ds) as [[x y]|] eqn:E2; [|discriminate].
  destruct (split_output body) as [[[h v1] v2]|] eqn:E3; [|discriminate].
  destruct (var_view v1) as [A'|] eqn:E4; [|discriminate].
  destruct (var_view v2) as [B'|] eqn:E5; [|discriminate].
  intro H; inversion H; subst.
  apply app_view_exact in E0; apply abs_view_exact in E1.
  apply two_view_exact in E2; apply split_output_exact in E3.
  apply var_view_exact in E4; apply var_view_exact in E5.
  subst; reflexivity.
Qed.
Theorem split_input_failure c : split_input c = None <->
  forall A B k d1 d2, c <> input A B k d1 d2.
Proof.
  split.
  - intros H A B k d1 d2 E; subst; discriminate.
  - intro H; destruct (split_input c) as [[[[[A B] k] d1] d2]|] eqn:E; [|reflexivity].
    apply split_input_exact in E; exfalso; eapply H; exact E.
Qed.
Theorem split_input_total c : split_input c = None \/
  exists A B k d1 d2, split_input c = Some (A,B,k,d1,d2).
Proof.
  destruct (split_input c) as [[[[[A B] k] d1] d2]|];
    [right; exists A,B,k,d1,d2; reflexivity|left; reflexivity].
Qed.
Definition contract c : option code :=
  match split_input c with
  | Some (A,B,k,d1,d2) => Some (output k d1 d2)
  | None => None
  end.
Theorem contract_input A B k d1 d2 :
  contract (input A B k d1 d2) = Some (output k d1 d2).
Proof. reflexivity. Qed.
Theorem contract_after_expand A B c expanded :
  expand A B c = Some expanded -> contract expanded = Some c.
Proof.
  unfold expand; destruct (split_output c) as [[[k d1] d2]|] eqn:E; [|discriminate].
  intro H; inversion H; subst; apply split_output_exact in E; subst; reflexivity.
Qed.
Theorem expand_after_contract c contracted : contract c = Some contracted ->
  exists A B, expand A B contracted = Some c.
Proof.
  unfold contract.
  destruct (split_input c) as [[[[[A B] k] d1] d2]|] eqn:E; [|discriminate].
  intro H; inversion H; subst; apply split_input_exact in E; subst.
  exists A,B; reflexivity.
Qed.

Definition first_input_origin : P.path := [P.Right;P.Right;P.Right;P.Left].
Definition second_input_origin : P.path :=
  [P.Right;P.Right;P.Right;P.Right;P.Right;P.Left].
Theorem input_origins A B k d1 d2 :
  P.lookup first_input_origin (input A B k d1 d2) = Some d1 /\
  P.lookup second_input_origin (input A B k d1 d2) = Some d2.
Proof. split; reflexivity. Qed.
Theorem input_origins_disjoint : forall p q,
  first_input_origin ++ p <> second_input_origin ++ q.
Proof. intros p q; discriminate. Qed.
Theorem inverse_preserves_occurrences A B c expanded k d1 d2 :
  split_output c = Some (k,d1,d2) -> expand A B c = Some expanded ->
  P.lookup first_origin c = P.lookup first_input_origin expanded /\
  P.lookup second_origin c = P.lookup second_input_origin expanded.
Proof.
  intros H E; apply split_output_exact in H; subst c.
  inversion E; subst; split; reflexivity.
Qed.

End ResourceOccurrenceRaw.
Print Assumptions ResourceOccurrenceRaw.split_output_exact.
Print Assumptions ResourceOccurrenceRaw.split_output_failure.
Print Assumptions ResourceOccurrenceRaw.extracted_origins.
Print Assumptions ResourceOccurrenceRaw.origins_disjoint.
Print Assumptions ResourceOccurrenceRaw.split_input_exact.
Print Assumptions ResourceOccurrenceRaw.contract_after_expand.
Print Assumptions ResourceOccurrenceRaw.expand_after_contract.
Print Assumptions ResourceOccurrenceRaw.inverse_preserves_occurrences.
