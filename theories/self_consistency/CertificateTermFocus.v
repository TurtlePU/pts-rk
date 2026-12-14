(** Syntax-directed coverage of scoped premise extraction. Every actual
    subject occurrence, including annotations, has a returned original
    certificate in exactly the context computed by the syntax traversal. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateInversion CertificateSkeletonViews CertificateSkeletonEndpointCost CertificateScopedFocus.

Module CertificateTermFocus.
Import NativeProofCodes.NativeProofCodes CertificateInversion.CertificateInversion CertificateSkeletonViews.CertificateSkeletonViews
  CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost CertificateScopedFocus.CertificateScopedFocus.

Inductive node : Type :=
| Node {n : nat} : Ctx nat n -> Term nat n -> node.
Definition subject_node x := match x with Place G p=>Node G (subject p) end.
Definition child_node (side : bool) x : option node :=
  match x with Node G t=>
    match t with
    | Π A B|lam A B=>Some (if side then Node (G & A) B else Node G A)
    | app f u=>Some (if side then Node G u else Node G f)
    | _=>None end
  end.
Fixpoint walk (path : list bool) x : option node :=
  match path with
  | Datatypes.nil=>Some x
  | Datatypes.cons side path=>match child_node side x with
      Some y=>walk path y|None=>None end
  end.

Theorem descend_subject side x : place_checked x ->
  option_map subject_node (fst (descend side x))=child_node side (subject_node x).
Proof.
  destruct x as [n G p];cbn [place_checked descend fst subject_node];intro HP;rewrite head_value.
  destruct (head_view _ p G HP) as [HC [HD [HS HE]]];rewrite <-HS.
  destruct (head p);cbn [direct] in HD;try discriminate;
    cbn [check] in HC;repeat rewrite andb_true_iff in HC;
    repeat match goal with H : _ /\ _ |- _=>destruct H end;
    repeat match goal with H : matchesb _ _ _=true |- _=>apply matchesb_correct in H;destruct H end;
    destruct side;cbn [child child_node subject option_map subject_node];congruence.
Qed.

Theorem locate_subject path : forall x,place_checked x ->
  option_map subject_node (fst (locate path x))=walk path (subject_node x).
Proof.
  induction path as [|side path IH];intros x HC;cbn [locate walk fst];[reflexivity|].
  rewrite <-(descend_subject side x HC).
  destruct (fst (descend side x)) as [y|] eqn:E;cbn [option_map fst];[|reflexivity].
  apply IH;exact (descend_checked side _ _ HC E).
Qed.

Theorem occurrence_covered path x z : place_checked x -> walk path (subject_node x)=Some z ->
  exists y,fst (locate path x)=Some y /\ subject_node y=z /\ place_checked y.
Proof.
  intros HC E;rewrite <-(locate_subject path x HC) in E.
  destruct (fst (locate path x)) as [y|] eqn:F;cbn [option_map] in E;[|discriminate].
  injection E as E;exists y;split;[reflexivity|split;[exact E|exact (locate_checked path _ _ HC F)]].
Qed.

End CertificateTermFocus.
Print Assumptions CertificateTermFocus.descend_subject.
Print Assumptions CertificateTermFocus.locate_subject.
Print Assumptions CertificateTermFocus.occurrence_covered.
