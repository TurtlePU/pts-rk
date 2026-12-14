(** Execute the guarded physical induction at the root and return its paired
    certificate in the three prescribed receiver tables. *)
From Stdlib Require Import List.
From ManuscriptStrongRoot Require Start.
From ManuscriptFinalRoot Require Digit Ceiling.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Request.
From ManuscriptWholeRoot Require Writer Payload Readback.
From ManuscriptWholeStart Require Formation.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.

Theorem at_occurrence (write : forall k, Main.writer k) : Writer.at_occurrence.
Proof.
 intros G e tags z R H K c t T x l v models tree pos wire chosen.
 pose(entry:=Writer.entry _ _ _ _ _ _ _ models).
 eapply(Digit.open_at G e c z _ entry (Writer.mark _ _ _ _ _ _ _ models)
    (Digit.below _ _ _ _ _ entry tree pos)).
 intros J f m u digit fee up;rewrite Payload.moved.
 pose proof(m _ tree)as old;unfold Writer.original in old;rewrite fact_rename in old;cbn [map]in old;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in old.
 pose proof(m _ pos)as where0;unfold Writer.position in where0;rewrite PhysicalOccurrence.occurs_ren in where0.
 pose proof(m _ wire)as tag;rewrite TagPackets.formula_ren in tag.
 pose proof(m _ chosen)as selected;rewrite Readback.selected_ren in selected.
 pose (env:=Ceiling.env_for (act f e)(rn f tags)(rn f z)(rn f R)(rn f H)(rn f K)).
 pose (a:=Ceiling.registers (act f e)(rn f z)(rn f R)(rn f H)(rn f K) u
    (rn f t)(rn f T)(rn f x)(rn f l)(act f v)).
 destruct (Start.prepare J (act f e)(rn f tags)(rn f z)(rn f R)(rn f H)(rn f K)
    (rn f c)(rn f t)(rn f T)(rn f x)(rn f l)(act f v) u
    (Writer.move _ _ _ _ _ _ _ _ _ m models) old where0 tag selected digit fee up)
    as [[[[[world fit] req] account] raw_room] tables].
 assert (guard:Main.guard J env a) by (constructor;assumption).
 pose (result:=Main.run write J env (rn f c) a world fit req guard).
 eapply (Request.read J a _ result); intros I g move q within pair.
 rewrite Payload.moved. exact (Payload.put _ _ _ _ q _ _ _ _ pair).
Qed.

Theorem elaborate (write : forall k, Main.writer k) : TraceEndpoint.elaborates.
Proof. exact (Formation.elaborate (at_occurrence write)). Qed.
Print Assumptions at_occurrence.
Print Assumptions elaborate.
