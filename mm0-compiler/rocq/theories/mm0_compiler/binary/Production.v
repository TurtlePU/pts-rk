From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax
  MM0SyntaxSoundness MM0ComputationalAdequacy.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Conversion.
From PTSrk.MM0Compiler.Binary Require Emit Grounding RawRules.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax MM0SyntaxSoundness.
Local Open Scope bool_scope.

Definition producible cs i a := forall height target s, i < height ->
  closed target = true -> normal target (Emit.raw_atom a) ->
  exists out, Emit.derive height Emit.bound cs i target s = Some out.
Definition history cs count prior := forall j a,
  Ground.row_at count prior j = Some a -> producible cs j a.

Lemma arguments_written args sorts : arguments_sorted [] args sorts = true ->
  forall s, exists out, Emit.expressions (map Emit.raw_expr args) s = Some out.
Proof.
  intros H%arguments_sorted_exact; induction H as [|x t xs ts X More IH]; intro s; [eexists; reflexivity|].
  destruct (Grounding.sorted_canonical _ _ X) as [C _].
  destruct (expression_written _ C s) as [s' W]; cbn [map Emit.expressions]; rewrite W; apply IH.
Qed.

Lemma children_written cs i prior args sorts hs goals ids k :
  history cs i prior -> i <= k -> arguments_sorted [] args sorts = true ->
  Forall2 (fun t a => Grounding.clause (length args) t a = true) hs goals ->
  Ground.matches i prior ids (map (substitute_atom (MM0ComputationalAdequacy.arguments args)) goals) = true ->
  forall s, exists out, Emit.visit (Emit.derive k Emit.bound cs) (map Emit.raw_expr args) i hs ids s = Some out.
Proof.
  intros Hist K Sorted P; revert ids; induction P as [|h g hs gs F Tail IH]; intros [|j ids] M s;
    cbn [map Ground.matches] in M; try discriminate; [eexists; reflexivity|].
  destruct (Ground.row_at i prior j) as [old|] eqn:E; [|discriminate].
  destruct (Ground.atom_eq old _) as [->|]; [|discriminate].
  assert (lt : j < i).
  { unfold Ground.row_at in E. destruct (Nat.ltb j i) eqn:L; [now apply Nat.ltb_lt|discriminate]. }
  destruct (Grounding.field _ _ _ _ Sorted F) as [C N].
  destruct (Hist _ _ E k _ s ltac:(lia) C N) as [s' W].
  cbn [Emit.visit]. rewrite (proj2 (Nat.ltb_lt _ _) lt), W; apply IH; exact M.
Qed.

Lemma from_step cs i prior c a : nth_error cs i = Some c -> history cs i prior ->
  Ground.step i prior c = Some a -> producible cs i a.
Proof.
  intros Row Hist. unfold Ground.step.
  destruct (nth_error all_axioms _) as [name|] eqn:Idx; [|discriminate].
  destruct (_ && _) eqn:G; [|discriminate]. intros [= <-].
  apply Bool.andb_true_iff in G as [sorted matches].
  destruct (Grounding.entry _ _ Idx) as [r [R [Params [F Hs]]]].
  pose proof sorted as typed; apply arguments_sorted_exact, Forall2_length in typed.
  rewrite <- typed in Params. rewrite Params in F,Hs.
  destruct (Grounding.field _ _ _ _ sorted F) as [Cc Nc].
  intros [|k] target s K Ct Nt; [lia|].
  cbn [Emit.derive]. rewrite Row,R.
  set (args := map Emit.raw_expr (Ground.actuals c)) in *.
  set (con := instantiate args (result r)) in *.
  assert (body : forall st, exists v,
    (match Emit.lookup Nat.eqb i (Emit.proofs st) with
    | Some slot => Some (Emit.reference slot st)
    | None =>
      match Emit.visit (Emit.derive k Emit.bound cs) args i (assumptions r) (Ground.refs c) st with
      | Some t => match Emit.expressions args t with
        | Some u => match Emit.expression con u with
          | Some v => Some (Emit.Script ((21%N,N.of_nat (Ground.rule_id c))::Emit.reversed v)
               (S (Emit.next_slot v)) (Emit.terms v) ((i,Emit.next_slot v)::Emit.proofs v))
          | None => None end | None => None end | None => None end end) = Some v).
  { intro st. destruct (Emit.lookup _ _ _) as [slot|]; [eauto|].
    destruct (children_written cs i prior (Ground.actuals c) _ (assumptions r) _ (Ground.refs c) k Hist ltac:(lia) sorted Hs matches st) as [t W].
    fold args in W; rewrite W.
    destruct (arguments_written _ _ sorted t) as [u U]. change (Emit.expressions args t = Some u) in U; rewrite U.
    destruct (expression_written _ Cc u) as [v V]; rewrite V; eauto. }
  destruct (Raw.equal target con) eqn:Eq; cbn [negb].
  - destruct (body s) as [v ->]; eauto.
  - destruct (expression_written _ Ct s) as [t ->].
    destruct (body t) as [v ->]. eapply common_normal; [apply Nat.le_refl|exact Nt|exact Nc].
Qed.

Lemma extend_history cs i prior c a : nth_error cs i = Some c -> history cs i prior ->
  Ground.step i prior c = Some a -> history cs (S i) (a::prior).
Proof.
  intros C H Step j b E. destruct (Nat.lt_trichotomy j i) as [L|[->|L]].
  - apply H. unfold Ground.row_at in *. rewrite (proj2 (Nat.ltb_lt _ _) L).
    rewrite (proj2 (Nat.ltb_lt j (S i)) ltac:(lia)) in E.
    replace (S i - S j) with (S (i - S j)) in E by lia. exact E.
  - unfold Ground.row_at in E. rewrite (proj2 (Nat.ltb_lt i (S i)) ltac:(lia)), Nat.sub_diag in E.
    injection E as <-. exact (from_step _ _ _ _ _ C H Step).
  - unfold Ground.row_at in E. rewrite (proj2 (Nat.ltb_ge j (S i)) ltac:(lia)) in E; discriminate.
Qed.

Lemma reached cs tail prefix prior root a : cs = prefix ++ tail ->
  history cs (length prefix) prior -> Ground.replay_from (length prefix) prior tail root = Some a ->
  producible cs root a.
Proof.
  revert prefix prior; induction tail as [|c rest IH]; intros prefix prior Eq H R.
  - now apply H.
  - cbn [Ground.replay_from] in R.
    destruct (Ground.step (length prefix) prior c) as [b|] eqn:S; [|discriminate].
    apply (IH (prefix ++ [c]) (b::prior)); [now rewrite <-app_assoc| |];
      rewrite length_app; cbn [length]; rewrite Nat.add_1_r; auto.
    apply (extend_history cs _ prior c b); [rewrite Eq, nth_error_app2, Nat.sub_diag; auto|exact H|exact S].
Qed.

Theorem script_total p m a : Ground.read None p = Some (m,a) ->
  exists s, Emit.script_for Emit.bound p = Some s.
Proof.
  intro E. destruct (Ground.read_sound _ _ _ _ E) as [_ [R [J _]]].
  pose proof (reached (Ground.calls p) (Ground.calls p) [] [] _ _ eq_refl
    (fun j b (h : Ground.row_at 0 [] j = Some b) => ltac:(destruct j; discriminate)) R) as ready.
  destruct (Grounding.sorted_canonical _ _ (quote_term_sorted _ m)) as [Cm Nm].
  destruct (Grounding.sorted_canonical _ _ (quote_term_sorted _ a)) as [Ca Na].
  unfold Emit.script_for. apply ready; [lia| |]; rewrite J; cbn [aH Emit.raw_atom map closed forallb].
  - now rewrite Cm,Ca.
  - apply builtin; [reflexivity|repeat constructor; assumption].
Qed.

Print Assumptions script_total.
