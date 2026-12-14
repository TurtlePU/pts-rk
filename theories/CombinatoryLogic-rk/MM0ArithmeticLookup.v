From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import -(notations) Context.
From PTSrk.Combinatory Require Import MM0NativeSyntax MM0ArithmeticSyntax
  MM0ArithmeticScope MM0ArithmeticOperations MM0ArithmeticOperationGuards.
Import ListNotations.

(** Literal standard-N transcription of PTSContext.mm1.  The rule sees only
    numeric projections, prior trace membership and the independent lift
    graph.  Neither native lookup nor a decoder occurs in its definition. *)
Module MM0ArithmeticLookup.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Module S := MM0ArithmeticScope.MM0ArithmeticScope.
Module O := MM0ArithmeticOperations.MM0ArithmeticOperations.
Module Q := MM0NativeSyntax.MM0NativeSyntax.
Module Guard := MM0ArithmeticOperationGuards.MM0ArithmeticOperationGuards.

Definition judgment G i T := A.pair G (A.pair i T).
Definition context_of j := A.first j.
Definition index_of j := A.first (A.second j).
Definition type_of j := A.second (A.second j).
Definition ZeroCase G i T :=
  G=A.cons (A.head G) (A.tail G) /\ i=0 /\ Guard.Lifted 0 (A.head G) T.
Definition TailCase G i T l :=
  exists B, In (judgment (A.tail G) (i-1) B) (A.list_decode l) /\ Guard.Lifted 0 B T.
Definition SuccCase G i T l :=
  G=A.cons (A.head G) (A.tail G) /\ i=S (i-1) /\ TailCase G i T l.
Definition LookupRule G i T l := ZeroCase G i T \/ SuccCase G i T l.
Definition LookupSteps j l := LookupRule (context_of j) (index_of j) (type_of j) l.
Definition Lookup G i T := A.numerical_derives LookupSteps (judgment G i T).
Definition ListSteps j xs := LookupSteps j (A.list_code xs).

Lemma context_projection G i T : context_of (judgment G i T)=G.
Proof. unfold context_of,judgment; apply A.first_pair. Qed.
Lemma index_projection G i T : index_of (judgment G i T)=i.
Proof. unfold index_of,judgment; now rewrite A.second_pair,A.first_pair. Qed.
Lemma type_projection G i T : type_of (judgment G i T)=T.
Proof. unfold type_of,judgment; now rewrite !A.second_pair. Qed.
Lemma lookup_step G i T xs : ListSteps (judgment G i T) xs <->
  LookupRule G i T (A.list_code xs).
Proof. unfold ListSteps,LookupSteps; now rewrite context_projection,index_projection,type_projection. Qed.
Lemma lookup_monotone j xs ys : incl xs ys -> ListSteps j xs -> ListSteps j ys.
Proof.
  unfold ListSteps,LookupSteps,LookupRule,SuccCase,TailCase; rewrite !A.list_decode_code.
  intros HI [HZ | [HG [Hi [B [HM HL]]]]]; [now left |].
  right; split; [exact HG | split; [exact Hi | exists B; split; auto]].
Qed.

(** A proof-side two-constructor view of accepted numeric traces. *)
Inductive Structure : nat -> nat -> nat -> Prop :=
| structure_zero G D T : O.Lifted 0 D T -> Structure (A.cons D G) 0 T
| structure_succ G D i B T : Structure G i B -> O.Lifted 0 B T ->
    Structure (A.cons D G) (S i) T.

Lemma lookup_rule_structure j xs :
  Forall (fun j => Structure (context_of j) (index_of j) (type_of j)) xs ->
  ListSteps j xs -> Structure (context_of j) (index_of j) (type_of j).
Proof.
  intros HP HR; rewrite Forall_forall in HP.
  unfold ListSteps,LookupSteps,LookupRule,ZeroCase,SuccCase,TailCase in HR.
  destruct HR as [[HG [Hi HL]] | [HG [Hi [B [HM HL]]]]].
  - apply Guard.lift_exact in HL; rewrite HG,Hi; constructor; exact HL.
  - apply Guard.lift_exact in HL.
    rewrite A.list_decode_code in HM; specialize (HP _ HM).
    rewrite context_projection,index_projection,type_projection in HP.
    rewrite HG,Hi; econstructor; eauto.
Qed.
Theorem lookup_structure G i T : Lookup G i T -> Structure G i T.
Proof.
  unfold Lookup; rewrite A.numerical_derives_exact; intro H.
  pose proof (A.derives_invariant ListSteps
    (fun j => Structure (context_of j) (index_of j) (type_of j))
    lookup_rule_structure _ H) as E.
  change (Structure (context_of (judgment G i T))
    (index_of (judgment G i T)) (type_of (judgment G i T))) in E.
  now rewrite context_projection,index_projection,type_projection in E.
Qed.
Theorem lookup_zero G D T : O.Lifted 0 D T -> Lookup (A.cons D G) 0 T.
Proof.
  intro HL; unfold Lookup; rewrite A.numerical_derives_exact.
  eapply A.derives_rule with (ps:=[]); [exact lookup_monotone | | constructor].
  apply lookup_step; left; unfold ZeroCase; rewrite A.head_cons,A.tail_cons; split; [reflexivity |].
  split; [reflexivity | now apply Guard.lift_exact].
Qed.
Theorem lookup_succ G D i B T : Lookup G i B -> O.Lifted 0 B T ->
  Lookup (A.cons D G) (S i) T.
Proof.
  intros HP HL; unfold Lookup in *; rewrite A.numerical_derives_exact in *.
  eapply A.derives_rule with (ps:=[judgment G i B]);
    [exact lookup_monotone | | constructor; [exact HP | constructor]].
  apply lookup_step; right; unfold SuccCase,TailCase;
    rewrite A.head_cons,A.tail_cons,Nat.sub_1_r; split; [reflexivity |].
  split; [reflexivity | exists B; rewrite A.list_decode_code; split; [now left |]].
  now apply Guard.lift_exact.
Qed.
Theorem lookup_structure_exact G i T : Lookup G i T <-> Structure G i T.
Proof.
  split; [apply lookup_structure | intro H; induction H;
    eauto using lookup_zero,lookup_succ].
Qed.
Lemma structure_empty i T : ~ Structure 0 i T.
Proof. intro H; inversion H; unfold A.cons in *; discriminate. Qed.
Lemma structure_view G i T : Structure G i T ->
  (i=0 /\ O.Lifted 0 (A.head G) T) \/
  exists j B, i=S j /\ Structure (A.tail G) j B /\ O.Lifted 0 B T.
Proof.
  intro H; destruct H as [G D T HL | G D i B T HR HL].
  - left; rewrite A.head_cons; auto.
  - right; exists i,B; rewrite A.tail_cons; auto.
Qed.
Lemma structure_cons G D i T : Structure (A.cons D G) i T ->
  (i=0 /\ O.Lifted 0 D T) \/
  exists j B, i=S j /\ Structure G j B /\ O.Lifted 0 B T.
Proof.
  intro H; apply structure_view in H; now rewrite A.head_cons,A.tail_cons in H.
Qed.

Theorem lookup_code n (G : Ctx nat n) (i : Fin n) :
  Lookup (A.context_code G) (Q.quote_fin i) (A.term_code (Context.index G i)).
Proof.
  induction G; dependent elimination i;
    cbn [A.context_code Q.quote_fin Context.index ctx_top ctx_pred fin_match].
  - apply lookup_zero, O.original_shift_exact; reflexivity.
  - eapply lookup_succ; [apply IHG | apply O.original_shift_exact; reflexivity].
Qed.
Theorem lookup_code_reconstruct n (G : Ctx nat n) i T :
  Lookup (A.context_code G) i T -> exists j : Fin n,
    i=Q.quote_fin j /\ T=A.term_code (Context.index G j).
Proof.
  intro H; apply lookup_structure in H; revert i T H.
  induction G; intros i T H.
  - exfalso; exact (structure_empty i T H).
  - cbn [A.context_code] in H; apply structure_cons in H.
    destruct H as [[-> HL] | [j [B [-> [HT HL]]]]].
    + apply O.original_shift_exact in HL; exists fzero; split; [reflexivity | exact HL].
    + destruct (IHG _ _ HT) as [k [-> ->]].
      apply O.original_shift_exact in HL; exists (fsucc k); split; [reflexivity | exact HL].
Qed.
Theorem lookup_code_exact n (G : Ctx nat n) (i : Fin n) T :
  Lookup (A.context_code G) (Q.quote_fin i) T <->
  T=A.term_code (Context.index G i).
Proof.
  split.
  - intro H; destruct (lookup_code_reconstruct _ G _ _ H) as [j [E HT]].
    apply Q.quote_fin_injective in E; now subst.
  - intros ->; apply lookup_code.
Qed.
Theorem lookup_reconstruct G i T : S.Context G -> Lookup G i T ->
  exists C : Ctx nat (length (A.list_decode G)), exists j : Fin (length (A.list_decode G)),
    G=A.context_code C /\ i=Q.quote_fin j /\ T=A.term_code (Context.index C j).
Proof.
  intros HG HT; destruct (S.context_reconstruct _ HG) as [C EC].
  assert (HC : Lookup (A.context_code C) i T) by congruence.
  destruct (lookup_code_reconstruct _ C _ _ HC) as [j [Ei ET]].
  exists C,j; auto.
Qed.
Theorem lookup_scoped_output G i T : S.Context G -> Lookup G i T ->
  i < length (A.list_decode G) /\ S.Scoped (length (A.list_decode G)) T.
Proof.
  intros HG HT; destruct (lookup_reconstruct _ _ _ HG HT) as [C [j [EC [-> ->]]]].
  split; [apply Q.quote_fin_bound | apply S.scoped_code].
Qed.

End MM0ArithmeticLookup.
Print Assumptions MM0ArithmeticLookup.lookup_structure_exact.
Print Assumptions MM0ArithmeticLookup.lookup_code_exact.
Print Assumptions MM0ArithmeticLookup.lookup_reconstruct.
Print Assumptions MM0ArithmeticLookup.lookup_scoped_output.
