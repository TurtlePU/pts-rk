(** The writer is specialized to a typing occurrence in the empty context.
    Its input fixes the original proof, the two subject wires, and the proof
    and grade of its chosen classifier. Only the new certificate is hidden. *)
From Stdlib Require Import List.
From ManuscriptFormationOffer Require Measured.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptSourceExit Require RootRows.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews HeadFacts.
From ManuscriptFormationHeight Require Depth.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptProbeSeed Require SeedAllocation.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation empty:=HeadFacts.empty.
Local Abbreviation sh:=shift_term.
Definition original (e:env)c t T:=fact(e 21)(Succ(e 20))Tree[c;tj(nc 0)empty t T].
Definition position (e:env)c:=PhysicalOccurrence.occurs(e 20)(e 8)c.
Record models G (e:env) tags z R H K:Type:=Models {
 entry:derives G(TraceEntry.entry e);room:derives G(TraceEntry.comparison_room e);
 mark:derives G(RootRows.mark e z);tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))tags);
 raw:derives G(model z R(Succ z));six:derives G(TypingProgram.model z R(Succ z)H);
 labels:derives G(CertificateLabels.model z K)
}.
Lemma move G J f e tags z R H K (m:mv G J f)(D:models G e tags z R H K):
 models J(act f e)(rn f tags)(rn f z)(rn f R)(rn f H)(rn f K).
Proof.
 destruct D as [a b c d r h k];constructor.
 - rewrite <-TraceEntry.entry_ren;exact(m _ a).
 - rewrite <-TraceEntry.comparison_room_ren;exact(m _ b).
 - rewrite <-RootRows.mark_ren;exact(m _ c).
 - pose proof(m _ d)as t;rewrite TagInductionRules.model_ren in t;exact t.
 - pose proof(m _ r)as t;rewrite model_rename in t;exact t.
 - pose proof(m _ h)as t;rewrite TypingViews.model_ren in t;exact t.
 - pose proof(m _ k)as t;rewrite SeedAllocation.label_ren in t;exact t.
Qed.
Definition row z H K cert s l A g:=CertificateLabels.paired z K z H Zero empty empty cert s l A g.
Definition written z H K s l A g:=BEx z(row(sh z)(sh H)(sh K)(Var 0)(sh s)(sh l)(sh A)(sh g)).
Lemma read G z H K s l A g Z (got:derives G(written z H K s l A g))
 (use:forall J f,mv G J f->forall cert,derives J(row(rn f z)(rn f H)(rn f K)cert(rn f s)(rn f l)(rn f A)(rn f g))->
   derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact got|]. refine(use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0) _);eapply and_right;apply here. Qed.
Definition selected (e:env) tags c T (v:env):=Measured.data(Trace.target e tags(nc 0)empty T c)v.
Definition at_occurrence:=forall G e tags z R H K c t T s l v,
 models G e tags z R H K->derives G(original e c t T)->derives G(position e c)->
 derives G(TagPackets.ready_formula(e 0)tags c s l)->derives G(selected e tags c T v)->
 derives G(written z H K s l(v 2)(v 4)).
