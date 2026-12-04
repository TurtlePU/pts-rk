(** Parameterized separation and Hw proof-line replay at one internally selected
    diagram. A replay asks for realizations only at the axiom lines it uses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From ModelChoice Require Virtual Selected Moves.
From ModelQuery Require World Syntax Encode.
From ModelData Require QueryColumn QuerySeparation.
From SelectedModel Require Certificate.
From Algebraic Require Admission Domain Selection Lines.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Theorem column {n} G (b:term n) xs (chosen:Admission.report G b xs) q ps a
 (scope:ModelQuery.Syntax.scoped q(S(length ps))) (params:Encode.admitted(Domain.world G xs)ps)
 (admitted:derives G(less_equal a(Admission.bank xs 0))) :
 derives G(QueryColumn.answer(Admission.bank xs)q ps a).
Proof.
 destruct(Admission.certificates G b xs chosen) as [_ [physical slices]].
 exact(QuerySeparation.run (Domain.world G xs) q ps a physical slices scope
    (Domain.room G b xs chosen _) params admitted).
Qed.
Theorem at_stop {n} G (b:term n) q ps a Z (scope:ModelQuery.Syntax.scoped q(S(length ps)))
 (st:derives G(Virtual.stop Selection.law b))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall xs,
  Admission.report J (trename r b)xs ->
  (Encode.admitted(Domain.world J xs)(map(trename r)ps) ->
   derives J(less_equal(trename r a)(Admission.bank xs 0)) ->
   derives J(QueryColumn.answer(Admission.bank xs)q(map(trename r)ps)(trename r a))) ->
  derives J(frename r Z)): derives G Z.
Proof.
 apply(Selection.select G b Z st);intros m J r inc xs chosen.
 apply(use m J r inc xs chosen);intros params cap;apply(column J _ xs chosen);[now rewrite length_map|exact params|exact cap].
Qed.
Theorem from_lines {tag} (ax:tag->option Hw.Syntax.formula) cert p
 (accepted:Hilbert.check ax cert p=true)
 (axioms:forall n G (b:term n) xs, Admission.report G b xs ->
       Lines.used ax (Domain.world G xs) cert):
 @derives 0 [] (implication Selection.stopped(Selection.sentence p)).
Proof.
 apply Selection.publish;intros n G b xs chosen.
 pose(w:=Domain.world G xs).
 pose(checked:=Lines.replay ax w cert p (axioms n G b xs chosen) accepted).
 apply(checked w (World.id w)(C.table xs)80(fun _=>0)).
 - repeat split;reflexivity.
 - lia.
 - intro i;exact(Domain.default G b xs chosen 0).
Qed.
Print Assumptions column.
Print Assumptions at_stop.
Print Assumptions from_lines.
