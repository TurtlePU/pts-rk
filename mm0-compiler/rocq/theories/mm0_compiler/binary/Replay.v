From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax MM0SyntaxSoundness.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Symbols Machine Arena Ledger.
From PTSrk.MM0Compiler.Binary Require Emit ProofReplay Templates Checked Numbering Statement File Program.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax MM0SyntaxSoundness.

Lemma replay_tail cs b : history cs b -> forall tail root,
  Ground.replay_from 0 [] (rev (calls b)++tail) root =
  Ground.replay_from (length b) (answers b) tail root.
Proof. induction 1; intros tail i; [reflexivity|]. cbn [calls map rev length].
  rewrite <-app_assoc; cbn [app]; rewrite IHhistory; cbn [Ground.replay_from]; now rewrite H3.
Qed.

Lemma addresses_later xs ids js : Numbering.addresses xs ids=Some js ->
  forall more, Numbering.addresses (xs++more) ids=Some js.
Proof. revert js; induction ids; cbn; intros js E more; auto.
  destruct (nth_error xs a) eqn:A; [|discriminate]. destruct (Numbering.addresses xs ids) eqn:F; [|discriminate].
  rewrite (nth_grow _ more _ _ A),(IHids _ eq_refl more); exact E. Qed.

Definition corresponds cs order i c := exists old, nth_error cs i=Some old /\ Numbering.original_call order c=Some old.
Lemma relations cs b : history cs b -> forall more,
  Forall2 (corresponds cs (order b++more)) (order b) (rev (calls b)).
Proof. induction 1; intros more; [constructor|].
  change (Forall2 (corresponds cs ((map source (rev b++[r]))++more))
    (map source (rev b++[r])) (rev (calls b)++[call r])).
  rewrite map_app,<-app_assoc; apply Forall2_app; auto. constructor; [|constructor].
  exists old; split; auto. unfold Numbering.original_call in *.
  destruct (Numbering.addresses (order b) (Ground.refs (call r))) eqn:A; [|discriminate].
  fold (order b); rewrite (addresses_later _ _ _ A); exact H2.
Qed.

Lemma distinct cs b : history cs b -> NoDup (order b).
Proof. intro H; unfold order; rewrite map_rev; apply NoDup_rev. induction H; cbn; constructor; auto.
  unfold order in H0; rewrite map_rev,<-in_rev in H0; exact H0. Qed.
Lemma unique_true xs : NoDup xs -> Numbering.unique xs=true.
Proof. induction 1; cbn [Numbering.unique]; auto; rewrite IHNoDup,Bool.andb_true_r; apply Bool.negb_true_iff.
  destruct (existsb _ _) eqn:E; auto. apply existsb_exists in E as [i [I B]]; apply Nat.eqb_eq in B; subst; contradiction.
Qed.
Lemma same_rows cs order ids calls : Forall2 (corresponds cs order) ids calls ->
  Numbering.same_rows cs order ids calls=true.
Proof. induction 1; cbn [Numbering.same_rows]; auto.
  destruct H as [old [O C]]; rewrite O,C; destruct (Checked.call_eq old old); congruence. Qed.

Lemma empty_valid cs : valid cs Emit.empty (Arena [] [] []) [].
Proof.
  constructor; [|reflexivity|constructor|intros [|j] r E; discriminate].
  constructor; [constructor|reflexivity|reflexivity|intros t [|p] E;discriminate|
    intros t k E;discriminate|intros t [|p] E;discriminate].
Qed.

Definition numbering s := rev (map fst (Emit.proofs s)).
Lemma order_exact cs s w b : valid cs s w b -> numbering s=order b.
Proof. intro V; unfold numbering,order; rewrite (indices _ _ _ _ V); unfold entries.
  rewrite map_map,map_rev; reflexivity. Qed.

Theorem certificate p m a s : Ground.read None p=Some(m,a) -> Emit.script_for Emit.bound p=Some s ->
  exists q, Machine.certificate (Ground.claim p) (rev (Emit.reversed s))=Some q /\
    Numbering.agrees p q (numbering s)=true /\ Ground.read None q=Some(m,a).
Proof.
  intros Read W; destruct (Ground.read_sound _ _ _ _ Read) as [_ [Replay [Claim _]]].
  pose proof (ProofReplay.reached (Ground.calls p) (Ground.calls p) [] [] _ _ eq_refl
    (fun j a (E:Ground.row_at 0 [] j=Some a)=>ltac:(destruct j; discriminate)) Replay) as Root.
  assert (T:Templates.denotes (Emit.raw_atom (Ground.claim p)) (judgment (Ground.claim p))).
  { rewrite Claim. apply Templates.node_denotes with (es:=[quote_term m;quote_term a]);
    [repeat first [apply Forall2_cons; [apply Templates.canonical with (ty:=TM); apply quote_term_sorted|]|apply Forall2_nil]|
     unfold expansion; assert (B:arguments_sorted [] [quote_term m;quote_term a] [TM;TM]=true)
       by (apply arguments_sorted_exact; constructor; [apply quote_term_sorted|constructor; [apply quote_term_sorted|constructor]]);
     cbn [inputs predicate predicate_inputs]; now rewrite B]. }
  destruct (Root (S (Ground.root p)) _ _ _ _ [] [] ltac:(lia) T (empty_valid _) W)
    as [w [b [j [ptr [V [_ [_ [F [K [ops [O Run]]]]]]]]]]].
  cbn [Emit.empty Emit.reversed] in O; rewrite app_nil_r in O.
  set (q:=Ground.Certificate (selected_rules all_axioms) (Ground.claim p) (rev (calls b)) j).
  exists q. split.
  - unfold Machine.certificate; rewrite O,rev_involutive. change (Machine.run ops initial=Some (load w [proof j ptr] (calls b) (answers b))) in Run.
    rewrite Run; cbn [bind load stack nodes]. rewrite (ProofReplay.atom_located _ _ _ _ _ (memory _ _ _ _ V) K (proj2 T)).
    cbn [bind]; destruct (Ground.atom_eq (Ground.claim p) (Ground.claim p)); [reflexivity|congruence].
  - pose proof (trace _ _ _ _ V) as Hist. split.
    + unfold Numbering.agrees; rewrite (order_exact _ _ _ _ V),(unique_true _ (distinct _ _ Hist)).
      cbn [q Ground.root Ground.calls]; rewrite (found_order _ _ _ _ F),Nat.eqb_refl.
      apply same_rows. specialize (relations _ _ Hist []) as Rel; now rewrite app_nil_r in Rel.
    + unfold Ground.read; cbn [q Ground.calls Ground.root Ground.schemas Ground.claim].
      destruct (list_eq_dec _ _ _); [|congruence]. unfold Ground.replay.
      pose proof (replay_tail _ _ Hist [] j) as E; rewrite app_nil_r in E; rewrite E.
      cbn [Ground.replay_from]; rewrite (found_answer _ _ _ _ F).
      destruct (Ground.atom_eq (Ground.claim p) (Ground.claim p)); [apply Ground.decode_exact; exact Claim|congruence].
Qed.

Theorem compile_written p m a s file : Ground.read None p=Some(m,a) ->
  Emit.script_for Emit.bound p=Some s -> File.write m a (rev (Emit.reversed s))=Some file ->
  Emit.compile p=Some(numbering s,file).
Proof.
  intros R W F; destruct (certificate _ _ _ _ R W) as [q [Qr [A G]]].
  pose proof (File.read_written _ _ _ _ F) as Read.
  destruct (Ground.read_sound _ _ _ _ R) as [_ [_ [J _]]]; rewrite J in Qr.
  assert (I:Checked.inspect file=Some q) by (unfold Checked.inspect; now rewrite Read).
  unfold Emit.compile,Numbering.seal; rewrite W,R,F,I. fold (numbering s); rewrite A.
  unfold Checked.read; now rewrite I,G.
Qed.
Print Assumptions certificate.
Print Assumptions compile_written.

Lemma pinned q m a : Ground.read None q=Some(m,a) ->
  Ground.read (Some (aH (quote_term m) (quote_term a))) q=Some(m,a).
Proof.
  intro H; destruct (Ground.read_sound _ _ _ _ H) as [_ [R [J _]]].
  unfold Ground.read in H|-*; destruct (list_eq_dec _ _ _); [|discriminate].
  rewrite R in H|-*. destruct (Ground.atom_eq (Ground.claim q) (Ground.claim q)); [|congruence].
  cbn [Ground.requested] in H|-*; rewrite <-J; destruct (Ground.atom_eq _ _); congruence.
Qed.
