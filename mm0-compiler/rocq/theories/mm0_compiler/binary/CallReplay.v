From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols Machine Unification Arena Ledger.
From PTSrk.MM0Compiler.Binary Require Emit Intern Physical Templates Numbering RawRules.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.

Inductive premises_at w b : list nat -> list term -> list Atom -> list (nat*nat) -> Prop :=
| no_premises : premises_at w b [] [] [] []
| one_premise i t a j p ids ts goals hs :
    found b i j a -> at_key w t p -> premises_at w b ids ts goals hs ->
    premises_at w b (i::ids) (t::ts) (a::goals) ((j,p)::hs).

Lemma premises_grow w z n b d ids ts goals hs : extends w z -> growth n b d ->
  premises_at w b ids ts goals hs -> premises_at z d ids ts goals hs.
Proof. intros E G H; induction H; constructor; eauto using key_grow,found_grow. Qed.

Lemma wires w b ids ts goals hs : premises_at w b ids ts goals hs ->
  Numbering.addresses (order b) (map fst hs)=Some ids /\
  Ground.matches (length b) (answers b) (map fst hs) goals=true /\
  Forall2 (at_key w) ts (map snd hs) /\ length goals=length hs.
Proof. induction 1; cbn [map fst snd Numbering.addresses Ground.matches length]; [auto|].
  destruct IHpremises_at as [A [M [P L]]]. rewrite (found_order _ _ _ _ H),A,(found_answer _ _ _ _ H).
  destruct (Ground.atom_eq a a); [repeat split; auto|congruence]. Qed.

Definition tag (h:nat*nat) := proof (fst h) (snd h).
Definition args c := map Emit.raw_expr (Ground.actuals c).
Definition head c r := instantiate (args c) (result r).
Definition inst c := substitute_atom (Templates.arguments (Ground.actuals c)).

Lemma send cs s w b i c r name hs ps p st :
  valid cs s w b -> ~In i (order b) -> nth_error cs i=Some c ->
  nth_error RawRules.rules (Ground.rule_id c)=Some r -> nth_error all_axioms (Ground.rule_id c)=Some name ->
  let decl:=axiom_rule name in let id:=Ground.rule_id c in let a:=inst c (conclusion decl) in
  parameters r=length (variables decl) ->
  arguments_sorted [] (Ground.actuals c) (variables decl)=true ->
  premises_at w b (Ground.refs c) (map (instantiate (args c)) (assumptions r))
    (map (inst c) (premises decl)) hs ->
  Forall2 (at_key w) (args c) ps -> at_key w (head c r) p ->
  meaning_of (head c r)=Some (judgment a) ->
  let out:=save i id s in let z:=push w (length b) p in
  let d:=Row i (Ground.Call id (Ground.actuals c) (map fst hs)) a (head c r) p (Emit.next_slot s)::b in
  valid cs out z d /\ found d i (length b) a /\
  segment s out w z (expr p::(rev (map expr ps) ++ (rev (map tag hs)++st)))
    (proof (length b) p::st) (calls b) (answers b) (calls d) (answers d).
Proof.
  intros V Fresh O R N decl id a Params Sorted Hyps K J Val out z d.
  destruct (wires _ _ _ _ _ _ Hyps) as [A [M [P L]]].
  pose proof Sorted as Len; apply arguments_sorted_exact,Forall2_length in Len.
  assert (LenP:length ps=length (variables decl)) by (apply Forall2_length in K; unfold args in K; rewrite length_map in K; lia).
  assert (LenH:length hs=length (premises decl)) by (rewrite length_map in L; lia).
  set (new:=Ground.Call id (Ground.actuals c) (map fst hs)).
  assert (Step:Ground.step (length b) (answers b) new=Some a).
  { unfold Ground.step,new; cbn [Ground.rule_id Ground.actuals Ground.refs]; unfold id,decl in *.
    rewrite N,Sorted; unfold inst,Templates.arguments in M; rewrite M; reflexivity. }
  assert (header:src_head cs i=Some (head c r)) by (unfold src_head; rewrite O,R; reflexivity).
  split.
  - apply install with (old:=c); auto. unfold Numbering.original_call,new; cbn; rewrite A; now destruct c.
  - split; [apply last_found|]. apply single with (cmd:=(21%N,N.of_nat id)); [reflexivity|].
    assert (atom:atom_at (pool w) p=Some a).
    { destruct (physical _ _ (memory _ _ _ _ V) _ _ J) as [j [ys [qs [v [_ [Q [_ U]]]]]]].
      rewrite Val in U; injection U as <-. unfold atom_at; now rewrite Q. }
    assert (objects_ok: objects (pool w) ps=Some (Ground.actuals c)).
    { eapply read_objects; [exact (memory _ _ _ _ V)|exact K|]. unfold args.
      apply arguments_sorted_exact in Sorted; clear -Sorted. induction Sorted; cbn; constructor; auto.
      exact (proj2 (Templates.canonical _ _ H)). }
    assert (unify:Unification.check false id (pool w) ps p (map snd hs)=true).
    { apply (Physical.checked false id (args c) (result r) (assumptions r) w s); [| |exact K|exact J|exact P].
      - exact (memory _ _ _ _ V).
      - unfold args; rewrite length_map,Len,<-Params; now apply Physical.each_rule. }
    unfold execute,theorem_call; cbn [load stack heap nodes rows results]; rewrite atom; cbn [bind].
    rewrite Nat2N.id; fold id in N; rewrite N; cbn [bind]; fold decl; rewrite <-LenP,(pop_order expr ptr (fun p=>eq_refl)),app_nil_r.
    cbn [bind]; rewrite objects_ok; cbn [bind]. rewrite <-LenH,(pop_order tag witness ltac:(now intros [])),app_nil_r.
    cbn [bind]; rewrite unify; unfold calls at 1; rewrite length_map; fold new; rewrite Step.
    cbn [bind]; destruct (Ground.atom_eq a a); [unfold calls; rewrite length_map; reflexivity|congruence].
Qed.
Print Assumptions send.
