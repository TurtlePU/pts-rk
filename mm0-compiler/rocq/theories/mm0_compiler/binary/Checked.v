From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax MM0SyntaxSoundness MM0GuardedSyntaxAlgebra.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require File Machine.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax MM0SyntaxSoundness MM0GuardedSyntaxAlgebra.

Definition inspect file :=
  match File.read file with
  | Some ((m,a),ops) => Machine.certificate (aH (quote_term m) (quote_term a)) ops
  | None => None end.

Definition read pin file :=
  match inspect file with Some cert => Ground.read pin cert | None => None end.

Theorem sound pin file m a : read pin file = Some (m,a) ->
  exists ops cert, File.read file = Some ((m,a),ops) /\ inspect file = Some cert /\
    Ground.schemas cert = selected_rules all_axioms /\
    Ground.replay (Ground.calls cert) (Ground.root cert) = Some (aH (quote_term m) (quote_term a)) /\
    (forall q, pin = Some q -> q = aH (quote_term m) (quote_term a)) /\
    @typ nat RankSorts 0 ε m a.
Proof.
  unfold read, inspect. destruct (File.read file) as [[[x y] ops]|] eqn:E; [|discriminate].
  set (j := aH (quote_term x) (quote_term y)).
  destruct (Machine.certificate j ops) as [c|] eqn:C; [|discriminate].
  intro H. pose proof (Ground.read_sound _ _ _ _ H) as [Hs [Hr [Hj [Hp [_ Ht]]]]].
  destruct (Machine.certificate_header _ _ _ C) as [_ Cc].
  rewrite Cc in Hj. unfold j, aH in Hj. injection Hj as Hm Ha.
  apply quote_term_injective in Hm, Ha. subst x y.
  exists ops,c; repeat split; auto. now rewrite Cc in Hr.
  all: intros q pin_q; specialize (Hp q pin_q); now rewrite Cc in Hp.
Qed.

Definition call_eq (c d : Ground.call) : {c=d}+{c<>d}.
Proof. decide equality; auto using Nat.eq_dec, list_eq_dec, MM0GuardedSyntaxAlgebra.expr_eq_dec. Defined.

(** The exporter can validate an arbitrary instruction proposal against the
    exact numbered rows. Every successful seal binds the same substitutions,
    ordered backward references, root, and public judgment to the bytes. *)
Definition seal (expected : Ground.certificate) ops :=
  match Ground.read None expected with
  | Some (m,a) => match File.write m a ops with
    | Some file => match inspect file with
      | Some actual =>
        if list_eq_dec call_eq (Ground.calls actual) (Ground.calls expected) then
          if Nat.eqb (Ground.root actual) (Ground.root expected) then Some file else None
        else None
      | None => None end
    | None => None end
  | None => None end.

Theorem seal_exact expected ops file : seal expected ops = Some file ->
  exists m a, Ground.read None expected = Some (m,a) /\ inspect file = Some expected /\
              File.read file = Some ((m,a),ops) /\ read None file = Some (m,a).
Proof.
  unfold seal. destruct (Ground.read None expected) as [[m a]|] eqn:E; [|discriminate].
  destruct (File.write m a ops) as [out|] eqn:W; [|discriminate].
  destruct (inspect out) as [actual|] eqn:R; [|discriminate].
  destruct (list_eq_dec _ _ _) as [Cs|]; [|discriminate].
  destruct (Nat.eqb _ _) eqn:Ri; [|discriminate]. apply Nat.eqb_eq in Ri.
  intros [= <-]. pose proof (File.read_written _ _ _ _ W) as F.
  pose proof (Ground.read_sound _ _ _ _ E) as [Hs [_ [Hj _]]].
  assert (A : Ground.schemas actual = selected_rules all_axioms /\
              Ground.claim actual = aH (quote_term m) (quote_term a)).
  { unfold inspect in R; rewrite F in R. exact (Machine.certificate_header _ _ _ R). }
  destruct A as [As Aj]. destruct actual, expected; cbn in As,Aj,Hj,Hs,Cs,Ri.
  subst; exists m,a; repeat split; auto. unfold read; now rewrite R.
Qed.

Print Assumptions sound.
Print Assumptions seal_exact.
