(** The standard prefix uses Hw's coded axiom enumeration. The tuple is
    selected outside the conjunction, so every axiom sees the same bank. *)
From Stdlib Require Import Lists.List PArith.PArith Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Fragments Require CodedFragments.
From ModelChoice Require Selected.
From ModelPacking Require Registers.
From SelectedModel Require Certificate Statement.
From TableHierarchy Require Language.
From Uniform Require Import Language.
From Algebraic Require Admission Domain Selection Lines Endpoint.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Definition accept := Theories.axiom_formula Theories.THFinite.
Definition realizes := forall n G (b:term n) xs, Admission.report G b xs ->
 forall tag p, accept tag=Some p -> Lines.valid (Domain.world G xs) p.
Definition line i := match CodedFragments.axiom_at i with
 | Some p=>Registers.later(TableHierarchy.Language.sentence p)
 | None=>Eq(N 0)(N 0) end.
Definition conjunction_at k := fold_right Both (Eq(N 0)(N 0)) (map line(seq 0(S k))).
Definition prefix {n} k : formula n := Statement.assertion Admission.criterion 18(conjunction_at k).
Theorem selected_at (all:realizes) {n} G (b:term n) xs
 (chosen:Admission.report G b xs) i : derives G(fm(Selected.registers xs)(line i)).
Proof.
 unfold line,CodedFragments.axiom_at.
 destruct(CodedFragments.tag_at(Pos.of_nat(S i)))as[tag|];[|apply equality_refl].
 destruct(Theories.axiom_formula Theories.THFinite tag)as[p|]eqn:eq;[|apply equality_refl].
 rewrite (Registers.formula_at _ n _ (C.table xs) (fun _=>eq_refl)).
 pose(w:=Domain.world G xs).
 apply(all n G b xs chosen tag p eq w (World.id w)(C.table xs)80(fun _=>0)).
 - repeat split;reflexivity.
 - lia.
 - intro j;exact(Domain.default G b xs chosen 0).
Qed.
Theorem shared (all:realizes) k : @derives 0 [] (implication Selection.stopped(prefix k)).
Proof.
 refine(Statement.from_stopped Admission.criterion (conjunction_at k) 0(Admission.fields 0)(Admission.seed 0) _).
 intros n G b xs chosen. unfold conjunction_at.
 induction(seq 0(S k))as[|i is ih];[apply equality_refl|].
 apply conjunction_intro;[apply(selected_at all G b xs chosen)|exact ih].
Qed.
Theorem checked (all:realizes) cert p (ok:Theories.check_proof Theories.THFinite cert p=true):
 @derives 0 [] (implication Selection.stopped(Selection.sentence p)).
Proof.
 apply(Endpoint.from_lines accept cert p ok).
 intros n G b xs chosen t q inside accepted;apply(all n G b xs chosen t q accepted).
Qed.
Print Assumptions shared.
Print Assumptions checked.
