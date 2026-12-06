(** Standard production has no truth-oracle premise: incidence is read
    directly from the supplied two numerical codes. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation FiniteTable.
From ModelPacking Require Reflection.
From ModelTruth Require Algebra AlgebraSeed.
From AppendixA Require FiniteCodes.
From ModelData Require Table Slice SliceTable.
Module Data := ModelData.Table.

Definition fields k E R c b i := match i with
 | 0 => Data.top k | 1 => E | 2 => R | 3 => c | 4 => b
 | 5 => Data.period k | 6 => Data.membership k
 | 7 => SliceTable.slice_period k E R | 8 => SliceTable.slices k E R c b
 | _ => 0 end.

Local Ltac every i bound :=
  rewrite Reflection.all_eval by discriminate; intros i bound.
Local Ltac write_ex :=
  rewrite Reflection.ex_eval by discriminate.
Local Ltac read_row := rewrite Validation.row_iff by (first [discriminate|intros;reflexivity]).

Lemma pushes k E R c b : Validation.holds (fields k E R c b) Slice.pushes.
Proof.
  unfold Slice.pushes. every e env. every x obj.
  change (e<=E) in env. change (x<=Data.top k) in obj.
  write_ex. pose (z:=SliceTable.push (Data.top k) E e x).
  assert (next:z<=E) by apply SliceTable.push_bound.
  exists z; split; [exact next|].
  change (exists q, q<=Data.top k /\ x+S (Data.top k)*e=z+S E*q).
  apply (proj2 (SliceTable.update_spec _ _ _ _ _ env obj next)); reflexivity.
Qed.

Lemma choices k E R c b : Validation.holds (fields k E R c b) Slice.choices.
Proof.
  unfold Slice.choices,Slice.parameters. every r rel. every e env. every a obj.
  change (r<=R) in rel. change (e<=E) in env. change (a<=Data.top k) in obj.
  write_ex. pose (y:=SliceTable.output k E c b r e a).
  assert (small:y<=Data.top k) by (eapply Nat.le_trans; [apply SliceTable.output_bound|assumption]).
  exists y; split; [exact small|]. unfold Slice.selected. read_row.
  apply (proj2 (SliceTable.slice_row k E R c b r e a y ltac:(auto) small)); reflexivity.
Qed.

Lemma bits k E R c b : Validation.holds (fields k E R c b) Slice.agree.
Proof.
  unfold Slice.agree,Slice.parameters. every r rel. every e env. every a container. every y small.
  change (r<=R) in rel. change (e<=E) in env.
  change (a<=Data.top k) in container. change (y<=Data.top k) in small.
  cbn [Validation.holds]. unfold Slice.selected. read_row. intro stored.
  apply (proj1 (SliceTable.slice_row k E R c b r e a y ltac:(auto) small)) in stored.
  every x obj. every z next. change (x<=Data.top k) in obj. change (z<=E) in next.
  intro eqn. change (exists q, q<=Data.top k /\ x+S (Data.top k)*e=z+S E*q) in eqn. apply (proj1 (SliceTable.update_spec _ _ _ _ _ env obj next)) in eqn.
  unfold Slice.bit,Algebra.equivalent,Slice.mem,Algebra.incidence.
  cbn [Validation.holds]. rewrite !Validation.row_iff by (first [discriminate|intros;reflexivity]).
  change (Validation.entry (Data.period k) (Data.membership k) x y <->
          Validation.entry (Data.period k) (Data.membership k) x a /\ Validation.entry c b r z).
  pose proof (Data.read k Data.memberb x y (proj1 (Data.top_spec k x) obj)
                (proj1 (Data.top_spec k y) small)) as Y.
  pose proof (Data.read k Data.memberb x a (proj1 (Data.top_spec k x) obj)
                (proj1 (Data.top_spec k a) container)) as A.
  change (Validation.entry (Data.period k) (Data.membership k) x y <-> FiniteCodes.member x y) in Y.
  change (Validation.entry (Data.period k) (Data.membership k) x a <-> FiniteCodes.member x a) in A.
  pose proof (SliceTable.bit k E c b r e a x obj) as law. rewrite <- stored, <- eqn in law.
  tauto.
Qed.

Theorem validated k E R c b : Validation.holds (fields k E R c b) Slice.validator.
Proof. exact (conj (pushes k E R c b) (conj (choices k E R c b) (bits k E R c b))). Qed.
Theorem ground k E R c b : proves (fields k E R c b) Slice.validator.
Proof. exact (proj1 (Reflection.ground _ Slice.bounded _) (validated k E R c b)). Qed.

Definition fee k E R c b := Data.bill k + E + R + c + b + SliceTable.slice_period k E R +
  SliceTable.storage (Data.top k) E R.
Lemma funded k E R c b i : fields k E R c b i <= fee k E R c b.
Proof.
  pose proof (Data.payload_bound k Data.memberb) as mem.
  pose proof (SliceTable.payload_bound k E R c b) as rows.
  assert (dom:Data.top k < Data.size k) by (apply Data.top_spec; reflexivity).
  unfold fields,fee. unfold Data.membership. unfold Data.bill in *.
  destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]]; lia.
Qed.

(** The incidence bank and assignment bounds are identical to the full Boolean
    relation algebra at every width, including width zero. *)
Definition standard k s :=
  let v := AlgebraSeed.seed (Data.top k) s in fields k (v 1) (v 2) (v 3) (v 4).
Lemma shared k s i : i < 5 -> standard k s i = AlgebraSeed.seed (Data.top k) s i.
Proof. intros small; destruct i as [|[|[|[|[|i]]]]]; try reflexivity; lia. Qed.
Theorem at_algebra k s : proves (standard k s) Slice.validator.
Proof. apply ground. Qed.

Print Assumptions validated.
Print Assumptions ground.
Print Assumptions funded.
Print Assumptions at_algebra.
