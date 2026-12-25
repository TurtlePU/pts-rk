From Stdlib Require Import Lists.List Logic.Eqdep_dec.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection RAMPortFusion
  RAMPortTrace PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixPartitionRefinement RadixMinimize.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A quotient symbol is the unique representative of its class.  The
    subtype prevents a caller from using two aliases as different agents. *)
Section Quotient.
Context {L : Set} (eqL : equality L) (f : L -> L) (I : forall x, f (f x) = f x).
Definition state := {x : L | f x = x}.
Definition decode (s : state) := proj1_sig s.
Definition encode (x : L) : state := exist _ (f x) (I x).
Lemma state_eq (x y : state) : decode x = decode y -> x = y.
Proof.
  destruct x as [x X], y as [y Y]; cbn [decode proj1_sig].
  intro E; subst y; now rewrite (UIP_dec eqL X Y).
Qed.
Lemma section_of s : encode (decode s) = s.
Proof. apply state_eq; exact (proj2_sig s). Qed.
Lemma constant x : encode (f x) = encode x.
Proof. apply state_eq, I. Qed.
Definition catalog xs :=
  map encode (filter (fun x => if eqL (f x) x then true else false) xs).
Lemma complete xs (all : forall x, In x xs) s : In s (catalog xs).
Proof.
  apply in_map_iff; exists (decode s); split; [apply section_of|].
  apply filter_In; split; [apply all|].
  destruct (eqL _ _); [reflexivity|exfalso; apply n, (proj2_sig s)].
Qed.

Context (pol : L -> bool) (ar : L -> nat)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)).
Definition positive (s : state) := pol (decode s).
Definition degree (s : state) := ar (decode s).
Definition table (p n : state) := option_map (place encode) (T (decode p) (decode n)).
Hypotheses (P : forall x, pol (f x) = pol x) (A : forall x, ar (f x) = ar x)
  (U : respects T f).

Lemma quotient_rule p n :
  table (encode p) (encode n) = option_map (place encode) (T p n).
Proof.
  assert (H : forall x y, option_map (place encode) (T x y) =
    option_map (place encode) (project T f x y)).
  { intros x y; unfold project; destruct (T x y); cbn [option_map]; [|reflexivity].
    rewrite place_twice; f_equal; symmetry; apply place_ext, constant. }
  change (option_map (place encode) (T (f p) (f n)) = option_map (place encode) (T p n)).
  rewrite !H, U; reflexivity.
Qed.

Theorem signature B : rules_well_formed pol ar T B ->
  rules_well_formed positive degree table B.
Proof.
  intros WF p n g; unfold table.
  destruct (T (decode p) (decode n)) as [h|] eqn:E; [|discriminate].
  intro H; inversion H; subst.
  pose proof (embedded encode pol positive ar degree T B _ _ _ P A WF E) as R.
  now rewrite !section_of in R.
Qed.

(** Relabelling commutes with an entire simultaneous scan, including
    blocked equations. The number of rounds and the work are unchanged. *)
Theorem path {X : Set} (g h : graph L X) d w :
  RAMPortTrace.path pol T g d w h ->
  RAMPortTrace.path positive table (place encode g) d w (place encode h).
Proof.
  induction 1; [constructor|].
  eapply RAMPortTrace.step; [|eassumption].
  eapply disjoint_round; [exact P|apply quotient_rule|eassumption].
Qed.
End Quotient.
Print Assumptions signature.
Print Assumptions path.
