(** A fixed family of fifteen ordinary H proof objects and an ordinary H
    input proof suffice for a checked proof at exactly margin zero. *)
From Hw Require Import Theories Syntax Hilbert HSetSemantics CertifiedProofSearch FullNATInterpretation SumInterpretation.
From Pi1Limits Require ZeroMarginLaws ZeroMarginRemoval ZeroMarginCalibration RelativeSumLocal.
Unset Implicit Arguments.
Inductive slot :=
 | arithmetic (c:ZeroMarginLaws.clause)
 | atomic (o:RelativeSumLocal.operation)
 | subpairs | covering.
Definition sentence c:=match c with
 | arithmetic a=>ZeroMarginLaws.sentence a
 | atomic o=>RelativeSumLocal.sentence o
 | subpairs=>RelativeSumLocal.subpairs | covering=>RelativeSumLocal.covering end.
Definition checked p:=Checked(axiom_formula TH)p.
Definition package := forall c,checked(sentence c).
Lemma deduction p (h:checked p):Provable TH p.
Proof. exact(check_sound _ _ _ (certificate_ok h)). Qed.
Definition produce (classic:h_classical):package.
Proof.
 destruct(ZeroMarginCalibration.fixed classic)as[arith sum].
 intro c;apply certified_single_proof;destruct c as[a|o| |].
 - exact(arith a).
 - exact(RelativeSumLocal.atomic sum o).
 - exact(RelativeSumLocal.subset sum).
 - exact(RelativeSumLocal.cover sum).
Defined.
Definition remove (proofs:package) n phi (ok:pi1_pred_sentenceb phi=true)
 (source:checked(full_nat_translation n(sum_translation phi))):checked(full_nat_translation 0 phi).
Proof.
 apply certified_single_proof;refine(ZeroMarginRemoval.remove _ _ n phi ok (deduction _ source)).
 - intro c;exact(deduction _ (proofs(arithmetic c))).
 - constructor;[intro o;exact(deduction _ (proofs(atomic o)))|exact(deduction _ (proofs subpairs))|exact(deduction _ (proofs covering))].
Defined.
Print Assumptions produce.
Print Assumptions remove.
