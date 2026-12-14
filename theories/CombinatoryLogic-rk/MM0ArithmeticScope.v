From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import -(notations) Context.
From PTSrk.Combinatory Require Import MM0NativeSyntax MM0ArithmeticSyntax.
Import ListNotations.

(** Standard-N interpretation of the literal scoping and context formulas.
    ScopeRule uses the actual tag/projection guards and membership in the
    earlier numerical trace. Native syntax is reconstructed only afterwards. *)
Module MM0ArithmeticScope.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Module Q := MM0NativeSyntax.MM0NativeSyntax.
Definition first_field t := A.head (A.tail t).
Definition second_field t := A.head (A.tail (A.tail t)).
Definition member j l := In j (A.list_decode l).
Definition ScopeRule n t l :=
  t = A.universe (first_field t) \/
  (t = A.variable (first_field t) /\ first_field t < n) \/
  (t = A.product (first_field t) (second_field t) /\
    member (A.pair n (first_field t)) l /\
    member (A.pair (S n) (second_field t)) l) \/
  (t = A.abstraction (first_field t) (second_field t) /\
    member (A.pair n (first_field t)) l /\
    member (A.pair (S n) (second_field t)) l) \/
  (t = A.application (first_field t) (second_field t) /\
    member (A.pair n (first_field t)) l /\
    member (A.pair n (second_field t)) l).
Definition ScopeSteps j l := ScopeRule (A.first j) (A.second j) l.
Definition Scoped n t := A.numerical_derives ScopeSteps (A.pair n t).
Definition ScopeListSteps j xs := ScopeSteps j (A.list_code xs).
Definition NativeScope n t := exists m : Term nat n, t=A.term_code m.

Lemma first_field_list tag x xs : first_field (A.list_code (tag::x::xs))=x.
Proof. unfold first_field; cbn [A.list_code]; rewrite A.tail_cons, A.head_cons; reflexivity. Qed.
Lemma second_field_list tag x y xs : second_field (A.list_code (tag::x::y::xs))=y.
Proof. unfold second_field; cbn [A.list_code]; rewrite !A.tail_cons, A.head_cons; reflexivity. Qed.
Lemma member_code j xs : member j (A.list_code xs) <-> In j xs.
Proof. unfold member; now rewrite A.list_decode_code. Qed.
Lemma scope_step_pair n t xs : ScopeListSteps (A.pair n t) xs <-> ScopeRule n t (A.list_code xs).
Proof. unfold ScopeListSteps, ScopeSteps; now rewrite A.first_pair, A.second_pair. Qed.
Lemma scope_monotone j xs ys : incl xs ys -> ScopeListSteps j xs -> ScopeListSteps j ys.
Proof.
  unfold ScopeListSteps, ScopeSteps, ScopeRule, member; rewrite !A.list_decode_code.
  intros HI [H | [H | [H | [H | H]]]].
  - now left.
  - right; now left.
  - right; right; left; destruct H as [E [H1 H2]]; repeat split; auto.
  - right; right; right; left; destruct H as [E [H1 H2]]; repeat split; auto.
  - right; right; right; right; destruct H as [E [H1 H2]]; repeat split; auto.
Qed.
Lemma scope_rule_native j xs : Forall (fun j => NativeScope (A.first j) (A.second j)) xs ->
  ScopeListSteps j xs -> NativeScope (A.first j) (A.second j).
Proof.
  intros HP HR; rewrite Forall_forall in HP.
  assert (HC : forall n t, member (A.pair n t) (A.list_code xs) -> NativeScope n t).
  { intros n t H; rewrite member_code in H; specialize (HP _ H).
    now rewrite A.first_pair, A.second_pair in HP. }
  unfold ScopeListSteps, ScopeSteps, ScopeRule in HR.
  destruct HR as [H | [[H Hi] | [[H [HD HB]] | [[H [HD HB]] | [H [HF HX]]]]]].
  - exists (𝓤 (first_field (A.second j))); exact H.
  - assert (HN : exists i : Fin (A.first j), first_field (A.second j)=Q.quote_fin i).
    { clear H HP HC; generalize (first_field (A.second j)), (A.first j), Hi.
      intros k n; revert k; induction n; intros [|k] Hk; try lia.
      - exists fzero; reflexivity.
      - destruct (IHn k ltac:(lia)) as [i ->]; exists (fsucc i); reflexivity. }
    destruct HN as [i Ei]; exists (var i); cbn [A.term_code]; congruence.
  - destruct (HC _ _ HD) as [d Ed], (HC _ _ HB) as [b Eb].
    exists (Π d b); cbn [A.term_code]; congruence.
  - destruct (HC _ _ HD) as [d Ed], (HC _ _ HB) as [b Eb].
    exists (lam d b); cbn [A.term_code]; congruence.
  - destruct (HC _ _ HF) as [f Ef], (HC _ _ HX) as [x Ex].
    exists (app f x); cbn [A.term_code]; congruence.
Qed.
Theorem scoped_reconstruct n t : Scoped n t -> NativeScope n t.
Proof.
  unfold Scoped; rewrite A.numerical_derives_exact; intro H.
  pose proof (A.derives_invariant ScopeListSteps
    (fun j => NativeScope (A.first j) (A.second j)) scope_rule_native _ H) as E.
  change (NativeScope (A.first (A.pair n t)) (A.second (A.pair n t))) in E.
  now rewrite A.first_pair, A.second_pair in E.
Qed.
Lemma fin_bound n (i : Fin n) : Q.quote_fin i < n.
Proof. induction i; cbn; lia. Qed.
Theorem scoped_code n (t : Term nat n) : Scoped n (A.term_code t).
Proof.
  unfold Scoped; rewrite A.numerical_derives_exact.
  induction t.
  - eapply A.derives_rule with (ps:=[]); [exact scope_monotone | | constructor].
    apply scope_step_pair; unfold ScopeRule; left; cbn [A.term_code];
      unfold A.universe; rewrite first_field_list; reflexivity.
  - eapply A.derives_rule with (ps:=[A.pair n (A.term_code t1); A.pair (S n) (A.term_code t2)]).
    + exact scope_monotone.
    + apply scope_step_pair; unfold ScopeRule; right; right; left; cbn [A.term_code];
        unfold A.product; rewrite first_field_list, second_field_list;
        split; [reflexivity | split; rewrite member_code; cbn; auto].
    + constructor; [exact IHt1 | constructor; [exact IHt2 | constructor]].
  - eapply A.derives_rule with (ps:=[]); [exact scope_monotone | | constructor].
    apply scope_step_pair; unfold ScopeRule; right; left; cbn [A.term_code];
      unfold A.variable; rewrite first_field_list; split; [reflexivity | apply fin_bound].
  - eapply A.derives_rule with (ps:=[A.pair n (A.term_code t1); A.pair (S n) (A.term_code t2)]).
    + exact scope_monotone.
    + apply scope_step_pair; unfold ScopeRule; right; right; right; left; cbn [A.term_code];
        unfold A.abstraction; rewrite first_field_list, second_field_list;
        split; [reflexivity | split; rewrite member_code; cbn; auto].
    + constructor; [exact IHt1 | constructor; [exact IHt2 | constructor]].
  - eapply A.derives_rule with (ps:=[A.pair n (A.term_code t1); A.pair n (A.term_code t2)]).
    + exact scope_monotone.
    + apply scope_step_pair; unfold ScopeRule; right; right; right; right; cbn [A.term_code];
        unfold A.application; rewrite first_field_list, second_field_list;
        split; [reflexivity | split; rewrite member_code; cbn; auto].
    + constructor; [exact IHt1 | constructor; [exact IHt2 | constructor]].
Qed.
Theorem scoped_exact n t : Scoped n t <-> exists m : Term nat n, t=A.term_code m.
Proof. split; [apply scoped_reconstruct | intros [m ->]; apply scoped_code]. Qed.

(** proofEdges lists each declaration paired with its literal earlier tail. *)
Fixpoint edges (xs : list nat) : list nat :=
  match xs with [] => [] | x::xs => A.pair x (A.list_code xs) :: edges xs end.
Definition ContextEntries e := Scoped (length (A.list_decode (A.second e))) (A.first e).
Definition Context G := Forall ContextEntries (edges (A.list_decode G)).
Lemma context_empty : Context 0.
Proof. constructor. Qed.
Lemma context_cons A0 G : Context (A.cons A0 G) <->
  Scoped (length (A.list_decode G)) A0 /\ Context G.
Proof.
  assert (E : A.list_decode (A.cons A0 G)=A0::A.list_decode G).
  { rewrite <- (A.list_code_decode G) at 1.
    change (A.list_decode (A.list_code (A0::A.list_decode G)) = A0::A.list_decode G).
    apply A.list_decode_code. }
  unfold Context; rewrite E; cbn [edges]; rewrite Forall_cons_iff.
  unfold ContextEntries at 1; rewrite A.first_pair, A.second_pair, A.list_decode_code; reflexivity.
Qed.
Theorem context_code_decode n (G : Ctx nat n) : length (A.list_decode (A.context_code G))=n.
Proof.
  induction G; [reflexivity |].
  change (length (A.list_decode (A.cons (A.term_code t) (A.context_code G)))=S n).
  rewrite <- (A.list_code_decode (A.context_code G)) at 1.
  change (length (A.list_decode (A.list_code (A.term_code t::A.list_decode (A.context_code G))))=S n).
  rewrite A.list_decode_code; cbn; congruence.
Qed.
Theorem context_code_scoped n (G : Ctx nat n) : Context (A.context_code G).
Proof.
  induction G; [apply context_empty |].
  cbn [A.context_code]; apply context_cons; split; auto.
  rewrite context_code_decode; apply scoped_code.
Qed.
Theorem context_reconstruct G : Context G ->
  exists C : Ctx nat (length (A.list_decode G)), G=A.context_code C.
Proof.
  assert (HC : forall xs, Context (A.list_code xs) ->
    exists C : Ctx nat (length xs), A.list_code xs=A.context_code C).
  { intro xs; induction xs as [|a xs IH]; intro H.
    - exists Context.ε; reflexivity.
    - change (Context (A.cons a (A.list_code xs))) in H.
      apply context_cons in H as [HA HG]; rewrite A.list_decode_code in HA.
      destruct (scoped_reconstruct _ _ HA) as [t Et].
      destruct (IH HG) as [C EC].
      exists (Context.cons C t); cbn [A.context_code A.list_code]; congruence. }
  intro H; assert (H' : Context (A.list_code (A.list_decode G)))
    by now rewrite A.list_code_decode.
  destruct (HC _ H') as [C EC]; exists C; now rewrite A.list_code_decode in EC.
Qed.

Theorem context_exact G : Context G <->
  exists C : Ctx nat (length (A.list_decode G)), G=A.context_code C.
Proof. split; [apply context_reconstruct | intros [C E]; rewrite E; apply context_code_scoped]. Qed.

End MM0ArithmeticScope.
Print Assumptions MM0ArithmeticScope.scoped_exact.
Print Assumptions MM0ArithmeticScope.context_exact.
