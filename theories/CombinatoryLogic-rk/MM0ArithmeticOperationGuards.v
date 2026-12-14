From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.Combinatory Require Import MM0ArithmeticSyntax MM0ArithmeticScope
  MM0ArithmeticOperations MM0ArithmeticOperationTraces.
Import ListNotations.

(** Literal projection guards of PTSOperations.mm1, including exact record
    shapes and earlier-trace membership.  The constructor presentation is
    compared with these formulas, not substituted for their definition. *)
Module MM0ArithmeticOperationGuards.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Module Sc := MM0ArithmeticScope.MM0ArithmeticScope.
Module O := MM0ArithmeticOperations.MM0ArithmeticOperations.
Module OT := MM0ArithmeticOperationTraces.MM0ArithmeticOperationTraces.
Definition field3 t := A.head (A.tail (A.tail (A.tail t))).
Definition field4 t := A.head (A.tail (A.tail (A.tail (A.tail t)))).
Definition member j l := In j (A.list_decode l).
Definition LiftU M N := M=A.universe (Sc.first_field M) /\ N=M.
Definition LiftLo k M N := M=A.variable (Sc.first_field M) /\ Sc.first_field M<k /\ N=M.
Definition LiftHi k M N := M=A.variable (Sc.first_field M) /\ k<=Sc.first_field M /\
  N=A.variable (S (Sc.first_field M)).
Definition LiftPi k M N l :=
  M=A.product (Sc.first_field M) (Sc.second_field M) /\
  N=A.product (Sc.first_field N) (Sc.second_field N) /\
  member (OT.LiftRecord k (Sc.first_field M) (Sc.first_field N)) l /\
  member (OT.LiftRecord (S k) (Sc.second_field M) (Sc.second_field N)) l.
Definition LiftLam k M N l :=
  M=A.abstraction (Sc.first_field M) (Sc.second_field M) /\
  N=A.abstraction (Sc.first_field N) (Sc.second_field N) /\
  member (OT.LiftRecord k (Sc.first_field M) (Sc.first_field N)) l /\
  member (OT.LiftRecord (S k) (Sc.second_field M) (Sc.second_field N)) l.
Definition LiftApp k M N l :=
  M=A.application (Sc.first_field M) (Sc.second_field M) /\
  N=A.application (Sc.first_field N) (Sc.second_field N) /\
  member (OT.LiftRecord k (Sc.first_field M) (Sc.first_field N)) l /\
  member (OT.LiftRecord k (Sc.second_field M) (Sc.second_field N)) l.
Definition LiftRule k M N l := LiftU M N \/ (LiftLo k M N \/ (LiftHi k M N \/
  (LiftPi k M N l \/ (LiftLam k M N l \/ LiftApp k M N l)))).
Definition SubU M N := M=A.universe (Sc.first_field M) /\ N=M.
Definition SubLo k M N := M=A.variable (Sc.first_field M) /\ Sc.first_field M<k /\ N=M.
Definition SubEq (k X M N : nat) := M=A.variable k /\ N=X.
Definition SubHi k M N := M=A.variable (S (Sc.first_field N)) /\
  N=A.variable (Sc.first_field N) /\ k<=Sc.first_field N.
Definition SubBinder k X d e d' e' l :=
  member (OT.SubRecord k X d d') l /\ exists Y,
  member (OT.LiftRecord 0 X Y) l /\ member (OT.SubRecord (S k) Y e e') l.
Definition SubPi k X M N l :=
  M=A.product (Sc.first_field M) (Sc.second_field M) /\
  N=A.product (Sc.first_field N) (Sc.second_field N) /\
  SubBinder k X (Sc.first_field M) (Sc.second_field M) (Sc.first_field N) (Sc.second_field N) l.
Definition SubLam k X M N l :=
  M=A.abstraction (Sc.first_field M) (Sc.second_field M) /\
  N=A.abstraction (Sc.first_field N) (Sc.second_field N) /\
  SubBinder k X (Sc.first_field M) (Sc.second_field M) (Sc.first_field N) (Sc.second_field N) l.
Definition SubApp k X M N l :=
  M=A.application (Sc.first_field M) (Sc.second_field M) /\
  N=A.application (Sc.first_field N) (Sc.second_field N) /\
  member (OT.SubRecord k X (Sc.first_field M) (Sc.first_field N)) l /\
  member (OT.SubRecord k X (Sc.second_field M) (Sc.second_field N)) l.
Definition SubRule k X M N l := SubU M N \/ (SubLo k M N \/ (SubEq k X M N \/
  (SubHi k M N \/ (SubPi k X M N l \/ (SubLam k X M N l \/ SubApp k X M N l))))).
Definition OperationRule j l :=
  (j=OT.LiftRecord (Sc.first_field j) (field3 j) (field4 j) /\
   LiftRule (Sc.first_field j) (field3 j) (field4 j) l) \/
  (j=OT.SubRecord (Sc.first_field j) (Sc.second_field j) (field3 j) (field4 j) /\
   SubRule (Sc.first_field j) (Sc.second_field j) (field3 j) (field4 j) l).

Lemma field3_list tag a b c xs : field3 (A.list_code (tag::a::b::c::xs))=c.
Proof. unfold field3; cbn [A.list_code]; rewrite !A.tail_cons,A.head_cons; reflexivity. Qed.
Lemma field4_list tag a b c d xs : field4 (A.list_code (tag::a::b::c::d::xs))=d.
Proof. unfold field4; cbn [A.list_code]; rewrite !A.tail_cons,A.head_cons; reflexivity. Qed.
Lemma first_universe i : Sc.first_field (A.universe i)=i.
Proof. apply Sc.first_field_list. Qed.
Lemma first_variable i : Sc.first_field (A.variable i)=i.
Proof. apply Sc.first_field_list. Qed.
Lemma first_product d e : Sc.first_field (A.product d e)=d.
Proof. apply Sc.first_field_list. Qed.
Lemma second_product d e : Sc.second_field (A.product d e)=e.
Proof. apply Sc.second_field_list. Qed.
Lemma first_abstraction d e : Sc.first_field (A.abstraction d e)=d.
Proof. apply Sc.first_field_list. Qed.
Lemma second_abstraction d e : Sc.second_field (A.abstraction d e)=e.
Proof. apply Sc.second_field_list. Qed.
Lemma first_application d e : Sc.first_field (A.application d e)=d.
Proof. apply Sc.first_field_list. Qed.
Lemma second_application d e : Sc.second_field (A.application d e)=e.
Proof. apply Sc.second_field_list. Qed.
Local Opaque A.list_code A.universe A.variable A.product A.abstraction A.application.

Lemma lift_entry k M N l : LiftRule k M N l -> OperationRule (OT.LiftRecord k M N) l.
Proof.
  intro H; left; unfold OT.LiftRecord;
    rewrite Sc.first_field_list,field3_list,field4_list; auto.
Qed.
Lemma sub_entry k X M N l : SubRule k X M N l -> OperationRule (OT.SubRecord k X M N) l.
Proof.
  intro H; right; unfold OT.SubRecord;
    rewrite Sc.first_field_list,Sc.second_field_list,field3_list,field4_list; auto.
Qed.
Lemma lift_guard_sound k M N l : LiftRule k M N l ->
  OT.OperationRule (OT.LiftRecord k M N) (A.list_decode l).
Proof.
  unfold LiftRule,LiftU,LiftLo,LiftHi,LiftPi,LiftLam,LiftApp,member; intro H.
  remember (Sc.first_field M) as m1 in H; remember (Sc.second_field M) as m2 in H;
    remember (Sc.first_field N) as n1 in H; remember (Sc.second_field N) as n2 in H.
  destruct H as [H | [H | [H | [H | [H | H]]]]].
  - destruct H as [HM HN]; subst N; rewrite HM; apply OT.op_lift_u.
  - destruct H as [HM [Hi HN]]; subst N; rewrite HM; apply OT.op_lift_lo; exact Hi.
  - destruct H as [HM [Hi HN]]; rewrite HM,HN; apply OT.op_lift_hi; exact Hi.
  - destruct H as [HM [HN [H1 H2]]]; rewrite HM,HN; apply OT.op_lift_pi; assumption.
  - destruct H as [HM [HN [H1 H2]]]; rewrite HM,HN; apply OT.op_lift_lam; assumption.
  - destruct H as [HM [HN [H1 H2]]]; rewrite HM,HN; apply OT.op_lift_app; assumption.

Qed.
Lemma sub_guard_sound k X M N l : SubRule k X M N l ->
  OT.OperationRule (OT.SubRecord k X M N) (A.list_decode l).
Proof.
  unfold SubRule,SubU,SubLo,SubEq,SubHi,SubPi,SubLam,SubApp,SubBinder,member; intro H.
  remember (Sc.first_field M) as m1 in H; remember (Sc.second_field M) as m2 in H;
    remember (Sc.first_field N) as n1 in H; remember (Sc.second_field N) as n2 in H.
  destruct H as [H | [H | [H | [H | [H | [H | H]]]]]].
  - destruct H as [HM HN]; subst N; rewrite HM; apply OT.op_sub_u.
  - destruct H as [HM [Hi HN]]; subst N; rewrite HM; apply OT.op_sub_lo; exact Hi.
  - destruct H as [HM HN]; rewrite HM,HN; apply OT.op_sub_eq.
  - destruct H as [HM [HN Hi]]; rewrite HM,HN; apply OT.op_sub_hi; exact Hi.
  - destruct H as [HM [HN [H1 [Y [H2 H3]]]]]; rewrite HM,HN; eapply OT.op_sub_pi; eassumption.
  - destruct H as [HM [HN [H1 [Y [H2 H3]]]]]; rewrite HM,HN; eapply OT.op_sub_lam; eassumption.
  - destruct H as [HM [HN [H1 H2]]]; rewrite HM,HN; apply OT.op_sub_app; assumption.

Qed.

Theorem operation_guard_sound j l : OperationRule j l -> OT.OperationRule j (A.list_decode l).
Proof.
  intros [[E H] | [E H]]; rewrite E; [apply lift_guard_sound | apply sub_guard_sound]; exact H.
Qed.
Theorem operation_guard_complete j l : OT.OperationRule j (A.list_decode l) -> OperationRule j l.
Proof.
  intro H; remember (A.list_decode l) as xs eqn:E in H; destruct H; subst.
  - apply lift_entry; left; unfold LiftU; rewrite first_universe; auto.
  - apply lift_entry; right; left; unfold LiftLo; rewrite first_variable; auto.
  - apply lift_entry; right; right; left; unfold LiftHi; rewrite !first_variable; auto.
  - apply lift_entry; right; right; right; left; unfold LiftPi,member;
      rewrite !first_product,!second_product; auto.
  - apply lift_entry; right; right; right; right; left; unfold LiftLam,member;
      rewrite !first_abstraction,!second_abstraction; auto.
  - apply lift_entry; right; right; right; right; right; unfold LiftApp,member;
      rewrite !first_application,!second_application; auto.
  - apply sub_entry; left; unfold SubU; rewrite first_universe; auto.
  - apply sub_entry; right; left; unfold SubLo; rewrite first_variable; auto.
  - apply sub_entry; right; right; left; unfold SubEq; auto.
  - apply sub_entry; right; right; right; left; unfold SubHi; rewrite !first_variable; auto.
  - apply sub_entry; right; right; right; right; left; unfold SubPi,SubBinder,member;
      rewrite !first_product,!second_product; repeat split; try assumption; eauto.
  - apply sub_entry; right; right; right; right; right; left; unfold SubLam,SubBinder,member;
      rewrite !first_abstraction,!second_abstraction; repeat split; try assumption; eauto.
  - apply sub_entry; right; right; right; right; right; right; unfold SubApp,member;
      rewrite !first_application,!second_application; auto.
Qed.
Theorem operation_rule_exact j l : OperationRule j l <-> OT.OperationRule j (A.list_decode l).
Proof. split; [apply operation_guard_sound | apply operation_guard_complete]. Qed.

Definition Lifted k M N := A.numerical_derives OperationRule (OT.LiftRecord k M N).
Definition Substituted k X M N := A.numerical_derives OperationRule (OT.SubRecord k X M N).
Lemma trace_exact xs : A.trace (fun j ys => OperationRule j (A.list_code ys)) xs <->
  A.trace (fun j ys => OT.OperationSteps j (A.list_code ys)) xs.
Proof.
  induction xs; cbn [A.trace]; [tauto |].
  rewrite operation_rule_exact,IHxs; reflexivity.
Qed.
Theorem derives_exact j : A.numerical_derives OperationRule j <->
  A.numerical_derives OT.OperationSteps j.
Proof.
  unfold A.numerical_derives,A.numerical_trace; split; intros [k [HT HM]];
    exists k; split; [apply trace_exact; exact HT | exact HM |
      apply trace_exact; exact HT | exact HM].
Qed.
Theorem lift_accepted_exact k M N : Lifted k M N <-> OT.LiftAccepted k M N.
Proof. unfold Lifted,OT.LiftAccepted; apply derives_exact. Qed.
Theorem sub_accepted_exact k X M N : Substituted k X M N <-> OT.SubAccepted k X M N.
Proof. unfold Substituted,OT.SubAccepted; apply derives_exact. Qed.
Theorem lift_exact k M N : Lifted k M N <-> O.Lifted k M N.
Proof. unfold Lifted; rewrite derives_exact; apply OT.lift_accepted_exact. Qed.
Theorem sub_exact k X M N : Substituted k X M N <-> O.Substituted k X M N.
Proof. unfold Substituted; rewrite derives_exact; apply OT.sub_accepted_exact. Qed.
End MM0ArithmeticOperationGuards.
Print Assumptions MM0ArithmeticOperationGuards.operation_rule_exact.
Print Assumptions MM0ArithmeticOperationGuards.derives_exact.
Print Assumptions MM0ArithmeticOperationGuards.lift_exact.
Print Assumptions MM0ArithmeticOperationGuards.sub_exact.

Print Assumptions MM0ArithmeticOperationGuards.lift_accepted_exact.
Print Assumptions MM0ArithmeticOperationGuards.sub_accepted_exact.
