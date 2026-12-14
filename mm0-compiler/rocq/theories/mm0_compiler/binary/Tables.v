From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols.
From PTSrk.MM0Compiler.Binary Require RawRules Unification.
Import ListNotations.
Local Open Scope bool_scope.

Definition shape t := match t with node tag xs => Some (tag,xs) | param _ => None end.
Definition params n := map param (seq 0 n).
Definition accepts def id n t hs :=
  match Unification.stream def id with
  | Some (a,code) => Nat.eqb a n &&
    Unification.run Raw.equal shape (length code) code [t] (params n) (rev hs)
  | None => false end.

Definition check_rule i r := accepts false i (parameters r) (result r) (assumptions r).
Definition check_definition i := let id := N.of_nat i in
  match RawRules.definition id with
  | Some t => accepts true i (length (inputs id)) t [] | None => true end.

Theorem literal_tables :
  forallb (fun ir => check_rule (fst ir) (snd ir)) (combine (seq 0 55) RawRules.rules) = true /\
  length RawRules.rules = 55 /\ forallb check_definition (seq 0 36) = true.
Proof. vm_compute; auto. Qed.

(** The same unification program validates every simultaneous substitution in
    the raw tree algebra. run_map separately states the realization conditions
    for interpreting the trees at shared pointers. *)
Theorem substitution def id n t hs :
  accepts def id n t hs = true -> forall env,
  exists code, Unification.stream def id = Some (n,code) /\
    Unification.run Raw.equal shape (length code) code [instantiate env t]
      (map (instantiate env) (params n)) (map (instantiate env) (rev hs)) = true.
Proof.
  unfold accepts. destruct (Unification.stream _ _) as [[a code]|] eqn:E; [|discriminate].
  intros [A H]%Bool.andb_true_iff env. apply Nat.eqb_eq in A; subst a.
  exists code; split; auto.
  apply (Unification.run_map Raw.equal Raw.equal shape shape (instantiate env)) with (st := [t]).
  - intros x y eq; apply Raw.equal_sound in eq; subst; apply Raw.equal_refl.
  - intros [i|tag args] h xs P; inversion P; reflexivity.
  - exact H.
Qed.

Print Assumptions literal_tables.
Print Assumptions substitution.
