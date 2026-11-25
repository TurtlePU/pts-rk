From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.Combinatory Require Import MM0ArithmeticSyntax MM0ArithmeticOperations.
Import ListNotations.
Module MM0ArithmeticOperationTraces.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Import MM0ArithmeticOperations.MM0ArithmeticOperations.
(** The joint operation trace uses the exact five-field records of
    PTSOperations.mm1.  Substitution under a binder refers to its actual
    earlier lift certificate; it is not a separate assumed operation. *)
Definition LiftRecord k M N := A.list_code [0;k;0;M;N].
Definition SubRecord k X M N := A.list_code [1;k;X;M;N].
Local Opaque A.list_code A.universe A.variable A.product A.abstraction A.application.
Inductive OperationRule : nat -> list nat -> Prop :=
| op_lift_u k i xs : OperationRule (LiftRecord k (A.universe i) (A.universe i)) xs
| op_lift_lo k i xs : i<k -> OperationRule (LiftRecord k (A.variable i) (A.variable i)) xs
| op_lift_hi k i xs : k<=i -> OperationRule (LiftRecord k (A.variable i) (A.variable (S i))) xs
| op_lift_pi k d e d' e' xs : In (LiftRecord k d d') xs -> In (LiftRecord (S k) e e') xs ->
    OperationRule (LiftRecord k (A.product d e) (A.product d' e')) xs
| op_lift_lam k d e d' e' xs : In (LiftRecord k d d') xs -> In (LiftRecord (S k) e e') xs ->
    OperationRule (LiftRecord k (A.abstraction d e) (A.abstraction d' e')) xs
| op_lift_app k d e d' e' xs : In (LiftRecord k d d') xs -> In (LiftRecord k e e') xs ->
    OperationRule (LiftRecord k (A.application d e) (A.application d' e')) xs
| op_sub_u k X i xs : OperationRule (SubRecord k X (A.universe i) (A.universe i)) xs
| op_sub_lo k X i xs : i<k -> OperationRule (SubRecord k X (A.variable i) (A.variable i)) xs
| op_sub_eq k X xs : OperationRule (SubRecord k X (A.variable k) X) xs
| op_sub_hi k X i xs : k<=i -> OperationRule (SubRecord k X (A.variable (S i)) (A.variable i)) xs
| op_sub_pi k X d e d' e' Y xs : In (SubRecord k X d d') xs -> In (LiftRecord 0 X Y) xs ->
    In (SubRecord (S k) Y e e') xs ->
    OperationRule (SubRecord k X (A.product d e) (A.product d' e')) xs
| op_sub_lam k X d e d' e' Y xs : In (SubRecord k X d d') xs -> In (LiftRecord 0 X Y) xs ->
    In (SubRecord (S k) Y e e') xs ->
    OperationRule (SubRecord k X (A.abstraction d e) (A.abstraction d' e')) xs
| op_sub_app k X d e d' e' xs : In (SubRecord k X d d') xs -> In (SubRecord k X e e') xs ->
    OperationRule (SubRecord k X (A.application d e) (A.application d' e')) xs.
Lemma operation_monotone j xs ys : incl xs ys -> OperationRule j xs -> OperationRule j ys.
Proof.
  intros HI H; destruct H.
  - apply op_lift_u.
  - apply op_lift_lo; assumption.
  - apply op_lift_hi; assumption.
  - apply op_lift_pi; auto.
  - apply op_lift_lam; auto.
  - apply op_lift_app; auto.
  - apply op_sub_u.
  - apply op_sub_lo; assumption.
  - apply op_sub_eq.
  - apply op_sub_hi; assumption.
  - eapply op_sub_pi; eauto.
  - eapply op_sub_lam; eauto.
  - apply op_sub_app; auto.
Qed.
Definition OperationMeaning j :=
  match A.list_decode j with
  | [0;k;0;M;N] => Lifted k M N
  | [1;k;X;M;N] => Substituted k X M N
  | _ => False end.
Lemma meaning_lift k M N : OperationMeaning (LiftRecord k M N) <-> Lifted k M N.
Proof. unfold OperationMeaning,LiftRecord; rewrite A.list_decode_code; reflexivity. Qed.
Lemma meaning_sub k X M N : OperationMeaning (SubRecord k X M N) <-> Substituted k X M N.
Proof. unfold OperationMeaning,SubRecord; rewrite A.list_decode_code; reflexivity. Qed.
Lemma operation_sound j xs : Forall OperationMeaning xs -> OperationRule j xs -> OperationMeaning j.
Proof.
  intros HP H; rewrite Forall_forall in HP; destruct H;
    unfold OperationMeaning,LiftRecord,SubRecord;
    rewrite A.list_decode_code; cbn;
    repeat match goal with
    | H : In (LiftRecord ?k ?M ?N) _ |- _ =>
      let P := fresh in pose proof (proj1 (meaning_lift k M N) (HP _ H)) as P; clear H
    | H : In (SubRecord ?k ?X ?M ?N) _ |- _ =>
      let P := fresh in pose proof (proj1 (meaning_sub k X M N) (HP _ H)) as P; clear H
    end.
  - apply lift_universe.
  - apply lift_low; assumption.
  - apply lift_high; assumption.
  - apply lift_product; assumption.
  - apply lift_abstraction; assumption.
  - apply lift_application; assumption.
  - apply sub_universe.
  - apply sub_low; assumption.
  - apply sub_equal.
  - apply sub_high; assumption.
  - eapply sub_product; eassumption.
  - eapply sub_abstraction; eassumption.
  - apply sub_application; assumption.

Qed.
Theorem lift_trace_complete k M N : Lifted k M N -> A.derives OperationRule (LiftRecord k M N).
Proof.
  intro H; induction H.
  - apply (A.derives_rule OperationRule operation_monotone _ []); constructor.
  - apply (A.derives_rule OperationRule operation_monotone _ []); [now constructor | constructor].
  - apply (A.derives_rule OperationRule operation_monotone _ []); [now constructor | constructor].
  - apply (A.derives_rule OperationRule operation_monotone _ [LiftRecord k d d';LiftRecord (S k) e e']);
      [constructor; cbn; auto | repeat constructor; assumption].
  - apply (A.derives_rule OperationRule operation_monotone _ [LiftRecord k d d';LiftRecord (S k) t t']);
      [constructor; cbn; auto | repeat constructor; assumption].
  - apply (A.derives_rule OperationRule operation_monotone _ [LiftRecord k f f';LiftRecord k x x']);
      [constructor; cbn; auto | repeat constructor; assumption].
Qed.
Theorem sub_trace_complete k X M N : Substituted k X M N -> A.derives OperationRule (SubRecord k X M N).
Proof.
  intro H; induction H.
  - apply (A.derives_rule OperationRule operation_monotone _ []); constructor.
  - apply (A.derives_rule OperationRule operation_monotone _ []); [now constructor | constructor].
  - apply (A.derives_rule OperationRule operation_monotone _ []); constructor.
  - apply (A.derives_rule OperationRule operation_monotone _ []); [now constructor | constructor].
  - apply (A.derives_rule OperationRule operation_monotone _
      [SubRecord k X d d';LiftRecord 0 X Y;SubRecord (S k) Y e e']);
      [econstructor; cbn; auto | repeat constructor; auto using lift_trace_complete].
  - apply (A.derives_rule OperationRule operation_monotone _
      [SubRecord k X d d';LiftRecord 0 X Y;SubRecord (S k) Y t t']);
      [econstructor; cbn; auto | repeat constructor; auto using lift_trace_complete].
  - apply (A.derives_rule OperationRule operation_monotone _ [SubRecord k X f f';SubRecord k X x x']);
      [constructor; cbn; auto | repeat constructor; assumption].
Qed.
Theorem lift_trace_exact k M N : A.derives OperationRule (LiftRecord k M N) <-> Lifted k M N.
Proof.
  split; [intro H; apply meaning_lift; exact (A.derives_invariant _ _ operation_sound _ H) |
    apply lift_trace_complete].
Qed.
Theorem sub_trace_exact k X M N : A.derives OperationRule (SubRecord k X M N) <-> Substituted k X M N.
Proof.
  split; [intro H; apply meaning_sub; exact (A.derives_invariant _ _ operation_sound _ H) |
    apply sub_trace_complete].
Qed.

Definition OperationSteps j l := OperationRule j (A.list_decode l).
Definition LiftAccepted k M N := A.numerical_derives OperationSteps (LiftRecord k M N).
Definition SubAccepted k X M N := A.numerical_derives OperationSteps (SubRecord k X M N).
Lemma operation_trace_literal xs :
  A.trace (fun j ys => OperationSteps j (A.list_code ys)) xs <-> A.trace OperationRule xs.
Proof. induction xs; cbn [A.trace]; [tauto | unfold OperationSteps; rewrite A.list_decode_code,IHxs; tauto]. Qed.
Lemma operation_derives_literal j : A.numerical_derives OperationSteps j <-> A.derives OperationRule j.
Proof.
  rewrite A.numerical_derives_exact; unfold A.derives; split; intros [xs [HT HM]];
    exists xs; split; [apply operation_trace_literal; exact HT | exact HM |
      apply operation_trace_literal; exact HT | exact HM].
Qed.
Theorem lift_accepted_exact k M N : LiftAccepted k M N <-> Lifted k M N.
Proof. unfold LiftAccepted; rewrite operation_derives_literal; apply lift_trace_exact. Qed.
Theorem sub_accepted_exact k X M N : SubAccepted k X M N <-> Substituted k X M N.
Proof. unfold SubAccepted; rewrite operation_derives_literal; apply sub_trace_exact. Qed.

End MM0ArithmeticOperationTraces.
Print Assumptions MM0ArithmeticOperationTraces.lift_accepted_exact.
Print Assumptions MM0ArithmeticOperationTraces.sub_accepted_exact.
