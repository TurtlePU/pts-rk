From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import -(notations) Context.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0NativeSyntax
  MM0ArithmeticSyntax.
Import ListNotations.

(** Independent arithmetic operation graphs, with exactly the constructor
    cases of PTSOperations.mm1.  Tree is unscoped syntax used only to prove
    graph functionality; native typing is not part of any rule. *)
Module MM0ArithmeticOperations.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Module Q := MM0NativeSyntax.MM0NativeSyntax.
Import MM0FiniteSignature.MM0FiniteSignature.

Inductive Tree :=
| TU : nat -> Tree | TV : nat -> Tree
| TP : Tree -> Tree -> Tree | TL : Tree -> Tree -> Tree
| TA : Tree -> Tree -> Tree.
Fixpoint code t := match t with
  | TU i => A.universe i | TV i => A.variable i
  | TP d e => A.product (code d) (code e)
  | TL d e => A.abstraction (code d) (code e)
  | TA d e => A.application (code d) (code e) end.
Fixpoint expr t := match t with
  | TU i => EU (Q.quote_nat i) | TV i => EV (Q.quote_nat i)
  | TP d e => EPi (expr d) (expr e)
  | TL d e => ELam (expr d) (expr e)
  | TA d e => EApp (expr d) (expr e) end.
Fixpoint native {n} (t : Term nat n) := match t with
  | 𝓤 i => TU i | var i => TV (Q.quote_fin i)
  | Π d e => TP (native d) (native e)
  | lam d e => TL (native d) (native e)
  | app d e => TA (native d) (native e) end.
Theorem native_code n (t : Term nat n) : code (native t)=A.term_code t.
Proof. induction t; cbn; congruence. Qed.
Theorem native_expr n (t : Term nat n) : expr (native t)=Q.quote_term t.
Proof. induction t; cbn; congruence. Qed.
Theorem expr_injective t u : expr t=expr u -> t=u.
Proof.
  revert u; induction t; destruct u; cbn; intro H; try discriminate;
    inversion H; subst; f_equal; eauto using Q.quote_nat_injective.
Qed.
Theorem code_injective t u : code t=code u -> t=u.
Proof.
  revert u; induction t; destruct u; cbn [code];
    unfold A.universe,A.variable,A.product,A.abstraction,A.application;
    intro H; apply A.list_code_injective in H; inversion H; subst;
    f_equal; auto.
Qed.

Fixpoint lift k t := match t with
  | TU i => TU i
  | TV i => TV (if k <=? i then S i else i)
  | TP d e => TP (lift k d) (lift (S k) e)
  | TL d e => TL (lift k d) (lift (S k) e)
  | TA d e => TA (lift k d) (lift k e) end.
Fixpoint sub k x t := match t with
  | TU i => TU i
  | TV i => if i <? k then TV i else if i =? k then x else TV (Nat.pred i)
  | TP d e => TP (sub k x d) (sub (S k) (lift 0 x) e)
  | TL d e => TL (sub k x d) (sub (S k) (lift 0 x) e)
  | TA d e => TA (sub k x d) (sub k x e) end.
Lemma expr_lift t k : expr (lift k t)=Q.raw_lift k (expr t).
Proof.
  revert k; induction t; intro k; cbn [lift expr].
  - symmetry; apply Q.raw_lift_universe.
  - rewrite Q.raw_lift_variable; destruct (k <=? n); reflexivity.
  - rewrite Q.raw_lift_pi, IHt1,IHt2; reflexivity.
  - rewrite Q.raw_lift_lam, IHt1,IHt2; reflexivity.
  - rewrite Q.raw_lift_app, IHt1,IHt2; reflexivity.
Qed.
Lemma expr_sub t k x : expr (sub k x t)=Q.raw_sub k (expr x) (expr t).
Proof.
  revert k x; induction t; intros k x; cbn [sub expr].
  - symmetry; apply Q.raw_sub_universe.
  - rewrite Q.raw_sub_variable; unfold Q.sub_index;
      destruct (n <? k), (n =? k); reflexivity.
  - rewrite Q.raw_sub_pi, IHt1,IHt2,expr_lift; reflexivity.
  - rewrite Q.raw_sub_lam, IHt1,IHt2,expr_lift; reflexivity.
  - rewrite Q.raw_sub_app, IHt1,IHt2; reflexivity.
Qed.
Theorem native_shift n (t : Term nat n) : lift 0 (native t)=native (shift t).
Proof. apply expr_injective; rewrite expr_lift,!native_expr,Q.quote_shift; reflexivity. Qed.
Theorem native_subst n (t : Term nat (S n)) (x : Term nat n) :
  sub 0 (native x) (native t)=native (subst t x).
Proof. apply expr_injective; rewrite expr_sub,!native_expr,Q.quote_subst; reflexivity. Qed.

Inductive Lifted : nat -> nat -> nat -> Prop :=
| lift_universe k i : Lifted k (A.universe i) (A.universe i)
| lift_low k i : i<k -> Lifted k (A.variable i) (A.variable i)
| lift_high k i : k<=i -> Lifted k (A.variable i) (A.variable (S i))
| lift_product k d e d' e' : Lifted k d d' -> Lifted (S k) e e' ->
    Lifted k (A.product d e) (A.product d' e')
| lift_abstraction k d t d' t' : Lifted k d d' -> Lifted (S k) t t' ->
    Lifted k (A.abstraction d t) (A.abstraction d' t')
| lift_application k f x f' x' : Lifted k f f' -> Lifted k x x' ->
    Lifted k (A.application f x) (A.application f' x').
Theorem lift_complete t k : Lifted k (code t) (code (lift k t)).
Proof.
  revert k; induction t; intro k; cbn [code lift]; try (constructor; auto).
  destruct (k <=? n) eqn:E; [apply lift_high, Nat.leb_le | apply lift_low, Nat.leb_gt]; exact E.
Qed.
Theorem lift_reconstruct k M N : Lifted k M N ->
  exists t, M=code t /\ N=code (lift k t).
Proof.
  intro H; induction H.
  - exists (TU i); auto.
  - exists (TV i); cbn [code lift]; rewrite (proj2 (Nat.leb_gt _ _) H); auto.
  - exists (TV i); cbn [code lift]; rewrite (proj2 (Nat.leb_le _ _) H); auto.
  - destruct IHLifted1 as [a [-> ->]], IHLifted2 as [b [-> ->]]; exists (TP a b); auto.
  - destruct IHLifted1 as [a [-> ->]], IHLifted2 as [b [-> ->]]; exists (TL a b); auto.
  - destruct IHLifted1 as [a [-> ->]], IHLifted2 as [b [-> ->]]; exists (TA a b); auto.
Qed.
Theorem lift_exact k t N : Lifted k (code t) N <-> N=code (lift k t).
Proof.
  split; [intro H; destruct (lift_reconstruct _ _ _ H) as [u [E EN]];
    apply code_injective in E; now subst | intro E; subst; apply lift_complete].
Qed.

Inductive Substituted : nat -> nat -> nat -> nat -> Prop :=
| sub_universe k X i : Substituted k X (A.universe i) (A.universe i)
| sub_low k X i : i<k -> Substituted k X (A.variable i) (A.variable i)
| sub_equal k X : Substituted k X (A.variable k) X
| sub_high k X i : k<=i -> Substituted k X (A.variable (S i)) (A.variable i)
| sub_product k X d e d' e' Y : Substituted k X d d' -> Lifted 0 X Y ->
    Substituted (S k) Y e e' -> Substituted k X (A.product d e) (A.product d' e')
| sub_abstraction k X d t d' t' Y : Substituted k X d d' -> Lifted 0 X Y ->
    Substituted (S k) Y t t' -> Substituted k X (A.abstraction d t) (A.abstraction d' t')
| sub_application k X f x f' x' : Substituted k X f f' -> Substituted k X x x' ->
    Substituted k X (A.application f x) (A.application f' x').
Theorem sub_complete t k x : Substituted k (code x) (code t) (code (sub k x t)).
Proof.
  revert k x; induction t; intros k x; cbn [sub code].
  - constructor.
  - destruct (n <? k) eqn:E; [apply sub_low, Nat.ltb_lt,E |].
    destruct (n =? k) eqn:F; [apply Nat.eqb_eq in F; subst; constructor |].
    apply Nat.ltb_ge in E; apply Nat.eqb_neq in F; destruct n; [lia |].
    apply sub_high; lia.
  - eapply sub_product; eauto using lift_complete.
  - eapply sub_abstraction; eauto using lift_complete.
  - constructor; auto.
Qed.
Theorem sub_reconstruct k X M N (H : Substituted k X M N) :
  forall x, X=code x -> exists t, M=code t /\ N=code (sub k x t).
Proof.
  induction H; intros v HX; subst X.
  - exists (TU i); auto.
  - exists (TV i); cbn [code sub]; rewrite (proj2 (Nat.ltb_lt _ _) H); auto.
  - exists (TV k); cbn [code sub]; rewrite Nat.ltb_irrefl,Nat.eqb_refl; auto.
  - exists (TV (S i)); cbn [code sub]; rewrite (proj2 (Nat.ltb_ge (S i) k) ltac:(lia)),
      (proj2 (Nat.eqb_neq (S i) k) ltac:(lia)); auto.
  - apply lift_exact in H0; subst Y.
    destruct (IHSubstituted1 v eq_refl) as [a [-> ->]],
      (IHSubstituted2 (lift 0 v) eq_refl) as [b [-> ->]]; exists (TP a b); auto.
  - apply lift_exact in H0; subst Y.
    destruct (IHSubstituted1 v eq_refl) as [a [-> ->]],
      (IHSubstituted2 (lift 0 v) eq_refl) as [b [-> ->]]; exists (TL a b); auto.
  - destruct (IHSubstituted1 v eq_refl) as [a [-> ->]],
      (IHSubstituted2 v eq_refl) as [b [-> ->]]; exists (TA a b); auto.
Qed.
Theorem sub_exact k x t N : Substituted k (code x) (code t) N <->
  N=code (sub k x t).
Proof.
  split; [intro H; destruct (sub_reconstruct _ _ _ _ H x eq_refl) as [u [E EN]];
    apply code_injective in E; now subst | intro E; subst; apply sub_complete].
Qed.
Theorem original_shift_exact n (t : Term nat n) N :
  Lifted 0 (A.term_code t) N <-> N=A.term_code (shift t).
Proof. rewrite <- !native_code, lift_exact,native_shift; reflexivity. Qed.
Theorem original_substitution_exact n (t : Term nat (S n)) (x : Term nat n) N :
  Substituted 0 (A.term_code x) (A.term_code t) N <-> N=A.term_code (subst t x).
Proof. rewrite <- !native_code, sub_exact,native_subst; reflexivity. Qed.


End MM0ArithmeticOperations.

Print Assumptions MM0ArithmeticOperations.lift_reconstruct.
Print Assumptions MM0ArithmeticOperations.sub_reconstruct.
Print Assumptions MM0ArithmeticOperations.original_shift_exact.
Print Assumptions MM0ArithmeticOperations.original_substitution_exact.
