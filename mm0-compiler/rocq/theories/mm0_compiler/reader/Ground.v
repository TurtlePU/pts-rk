From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms
  MM0SyntaxSoundness MM0ComputationalAdequacy MM0GuardedSyntaxAlgebra
  MM0NativeSyntax MM0HilbertAdequacy.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness
  MM0NativeSyntax.

(** One row per MM0 call, in execution order. Premise indices address earlier
    rows from zero. The public conclusion and the selected root are independent
    fields of the decoded theorem. All public axioms occur in physical order. *)
Record call := Call { rule_id : nat; actuals : list Expr; refs : list nat }.
Record certificate := Certificate { schemas : list PositiveRule; claim : Atom;
  calls : list call; root : nat }.

Definition atom_eq := ground_atom_eq_dec MM0GuardedSyntaxAlgebra.expr_eq_dec.
Definition rule_eq (x y : PositiveRule) : {x = y} + {x <> y}.
Proof. decide equality; auto using atom_eq, list_eq_dec, sort_eq_dec. Defined.

(** Keep completed rows newest first, so adding a call shares the entire
    prefix. MM0 indices still address the oldest row as zero. *)
Definition row_at (count : nat) (prior : list Atom) i :=
  if Nat.ltb i count then nth_error prior (count - S i) else None.

Lemma row_at_numbering rows i :
  row_at (length rows) (rev rows) i = nth_error rows i.
Proof.
  pose proof (nth_error_rev i (rev rows)) as E.
  rewrite length_rev, rev_involutive in E. exact (eq_sym E).
Qed.

Lemma row_at_in count prior i a : row_at count prior i = Some a -> In a prior.
Proof.
  unfold row_at; destruct (Nat.ltb i count); [apply nth_error_In | discriminate].
Qed.

Fixpoint matches count (prior : list Atom) (ids : list nat) (goals : list Atom) : bool :=
  match ids, goals with
  | [], [] => true
  | i :: is', a :: rest =>
      match row_at count prior i with
      | Some found => if atom_eq found a then matches count prior is' rest else false
      | None => false
      end
  | _, _ => false
  end.

Definition verified a := inhabited (Derivation all_axioms a).

Lemma matches_sound count prior ids goals :
  Forall verified prior -> matches count prior ids goals = true -> Forall verified goals.
Proof.
  intros Hp; revert goals; induction ids as [|i ids IH]; intros [|a rest];
    cbn [matches]; try discriminate; auto.
  destruct (row_at count prior i) as [found|] eqn:E; [|discriminate].
  destruct (atom_eq found a) as [->|]; [|discriminate].
  intro H; constructor; [|now apply IH].
  eapply Forall_forall; [exact Hp | eapply row_at_in; eassumption].
Qed.

Definition step count (prior : list Atom) (c : call) : option Atom :=
  match nth_error all_axioms (rule_id c) with
  | None => None
  | Some name =>
      let r := axiom_rule name in
      let inst := substitute_atom (MM0ComputationalAdequacy.arguments (actuals c)) in
      if arguments_sorted [] (actuals c) (variables r) &&
         matches count prior (refs c) (map inst (premises r))
      then Some (inst (conclusion r)) else None
  end.

Lemma step_sound count prior c a : Forall verified prior -> step count prior c = Some a -> verified a.
Proof.
  intros Hp; unfold step; destruct (nth_error all_axioms (rule_id c)) as [name|];
    [|discriminate].
  destruct (_ && _) eqn:E; [|discriminate].
  intros [= <-]; apply andb_true_iff in E as [Ha Hr].
  apply MM0ComputationalAdequacy.source_rule.
  - now apply arguments_sorted_exact.
  - eapply matches_sound; eassumption.
Qed.

Fixpoint replay_from count (prior : list Atom) (cs : list call) (i : nat) : option Atom :=
  match cs with
  | [] => row_at count prior i
  | c :: tail => match step count prior c with
    | Some a => replay_from (S count) (a :: prior) tail i
    | None => None
    end
  end.

Definition replay := replay_from 0 [].

Theorem replay_sound cs i a : replay cs i = Some a -> verified a.
Proof.
  assert (run : forall count prior, Forall verified prior ->
       replay_from count prior cs i = Some a -> verified a).
  { induction cs as [|c tail IH]; intros count prior Hp; cbn [replay_from].
    - intro E; eapply Forall_forall; [exact Hp | eapply row_at_in; eassumption].
    - destruct (step count prior c) as [b|] eqn:E; [|discriminate].
      apply IH; constructor; [eapply step_sound; eassumption | exact Hp]. }
  apply run; constructor.
Qed.

Definition decode (a : Atom) : option (Term nat 0 * Term nat 0) :=
  match a with
  | (PH, [m;t]) => match decode_term 0 m, decode_term 0 t with
    | Some subject, Some classifier => Some (subject,classifier)
    | _, _ => None
    end
  | _ => None
  end.

Lemma decode_exact a m t : decode a = Some (m,t) <->
  a = aH (quote_term m) (quote_term t).
Proof.
  split.
  - destruct a as [p es]; destruct p; try discriminate.
    destruct es as [|x [|y [|extra rest]]]; try discriminate.
    cbn [decode]; destruct (decode_term 0 x) eqn:Ex; [|discriminate].
    destruct (decode_term 0 y) eqn:Ey; [|discriminate].
    intros [= -> ->]; apply decode_term_exact in Ex, Ey; now subst.
  - intros ->; cbn [aH decode]; now rewrite !decode_quote_term.
Qed.

Definition requested (pin : option Atom) (a : Atom) :=
  match pin with None => true | Some q => if atom_eq a q then true else false end.

Definition read (pin : option Atom) (p : certificate) : option (Term nat 0 * Term nat 0) :=
  if list_eq_dec rule_eq (schemas p) (selected_rules all_axioms) then
    match replay (calls p) (root p) with
    | Some a => if atom_eq a (claim p) then
                  if requested pin a then decode a else None
                else None
    | None => None
    end
  else None.

Theorem read_sound pin p m t : read pin p = Some (m,t) ->
  schemas p = selected_rules all_axioms /\
  replay (calls p) (root p) = Some (claim p) /\
  claim p = aH (quote_term m) (quote_term t) /\
  (forall q, pin = Some q -> q = claim p) /\
  inhabited (Derivation all_axioms (claim p)) /\ @typ nat RankSorts 0 ε m t.
Proof.
  unfold read; destruct (list_eq_dec _ _ _) as [Hs|]; [|discriminate].
  destruct (replay (calls p) (root p)) as [a|] eqn:Hr; [|discriminate].
  destruct (atom_eq a (claim p)) as [->|]; [|discriminate].
  destruct (requested pin (claim p)) eqn:Hpin; [|discriminate].
  intro H; apply decode_exact in H.
  pose proof (replay_sound _ _ _ Hr) as Hd.
  split; [exact Hs|]. split; [reflexivity|]. split; [exact H|].
  split.
  - intros q ->; unfold requested in Hpin; destruct (atom_eq _ _); congruence.
  - split; [exact Hd|]. rewrite H in Hd; destruct Hd as [d].
    destruct (MM0HilbertAdequacy.source_original_typing _ _ _ d)
      as [m' [t' [Em [Et typed]]]].
    apply quote_term_injective in Em, Et; now subst.
Qed.

Print Assumptions replay_sound.
Print Assumptions decode_exact.
Print Assumptions read_sound.

(** The statement fixes both annotated trees even when the proof calls differ. *)
Theorem same_judgment p1 p2 pin1 pin2 m1 t1 m2 t2 :
  read pin1 p1 = Some (m1,t1) -> read pin2 p2 = Some (m2,t2) ->
  claim p1 = claim p2 -> m1 = m2 /\ t1 = t2.
Proof.
  intros H1 H2 E.
  apply read_sound in H1 as [_ [_ [H1 _]]].
  apply read_sound in H2 as [_ [_ [H2 _]]].
  assert (decode (claim p1) = Some (m1,t1)) by now apply decode_exact.
  rewrite E in H.
  assert (decode (claim p2) = Some (m2,t2)) by now apply decode_exact.
  split; congruence.
Qed.

Print Assumptions same_judgment.
