(** Original Hw separation with arbitrary admitted parameters, including every
    iterate of the hierarchy function in its bounding term. *)
From Stdlib Require Import Lists.List Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From ModelQuery Require World Syntax Physical.
From HSepAdapter Require AtGraph Graph Named.
From ModelData Require Slice.
From SelectedModel Require Certificate.
From Algebraic Require Admission Domain Selection Lines Endpoint.
From SeparationTest Require Source.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Theorem valid {n} G (b:term n) xs (chosen:Admission.report G b xs) a p
 (language:Theories.term_wf Theories.TH a=true) :
 Lines.valid (Domain.world G xs)(Theories.separation_formula a p).
Proof.
 pose(w:=Domain.world G xs).
 assert(laws:Graph.valid w) by exact(Graph.from_checked (w:=w)(C.table xs)
      eq_refl eq_refl eq_refl (Domain.checked G b xs chosen)).
 destruct(Admission.certificates G b xs chosen) as [_ [physical slices]].
 intros j g s f env frame fresh fits.
 apply(AtGraph.at_parameters j s a p f env frame (Graph.moved g laws)
    (World.keep g _ physical)(World.keep g _ slices)language fresh fits).
 apply(ModelQuery.Syntax.room_move g),(Domain.room G b xs chosen).
Qed.
Theorem stopped a p (language:Theories.term_wf Theories.TH a=true) :
 @derives 0 [] (implication Selection.stopped(Selection.sentence(Theories.separation_formula a p))).
Proof.
 apply Selection.publish;intros n G b xs chosen.
 pose(w:=Domain.world G xs);apply(valid G b xs chosen a p language w (World.id w)
      (C.table xs)80(fun _=>0)).
 - repeat split;reflexivity.
 - lia.
 - intro i;exact(Domain.default G b xs chosen 0).
Qed.
Theorem singleton : Theories.check_proof Theories.THFinite Source.lines Source.claim=true /\
 ProofCode.check_code_for Theories.THFinite Source.claim
    (ProofCode.encode_packet_code(ProofCode.Packet Theories.THFinite Source.claim Source.lines))=true /\
 @derives 0 [] (implication Selection.stopped(Selection.sentence Source.claim)).
Proof.
 pose proof(Source.accepted Theories.THFinite (or_intror eq_refl))as [_ [_ [lines code]]].
 split;[exact lines|split;[exact code|]].
 apply (Endpoint.from_lines (Theories.axiom_formula Theories.THFinite) Source.lines Source.claim lines).
 intros n G b xs chosen t p used accepted.
 change ((@Hilbert.Line _ Source.law (Hilbert.Ax Source.tag))=Hilbert.Line p(Hilbert.Ax t) \/
        Hilbert.Line (Hw.Syntax.All Source.law)(Hilbert.Gen 0)=Hilbert.Line p(Hilbert.Ax t) \/
        Hilbert.Line Source.claim(Hilbert.Gen 1)=Hilbert.Line p(Hilbert.Ax t) \/ False)in used.
 destruct used as[eq|[no|[no|[]]]];try discriminate;inversion eq;subst.
 exact(valid G b xs chosen Source.base Source.predicate eq_refl).
Qed.
Print Assumptions valid.
Print Assumptions stopped.
Print Assumptions singleton.
