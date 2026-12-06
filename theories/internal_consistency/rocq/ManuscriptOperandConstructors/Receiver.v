(** Allocate both auxiliary original tables for a converted variable operand.
    All three shifts may be supplied in the caller's original source table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From ManuscriptErasureShift Require Import Carrier Clause.
From ManuscriptSignedShift Require Allocated.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptOperandWeakening Require VariableEndpoint Result Conversion Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Lemma receiver_ren z f:rn f(receiver z)=receiver(rn f z).
Proof. unfold receiver,Schedule.receiver,Schedule.shifts,Schedule.middle,start;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Theorem variable G V H W R z U P T L LV LH X O n D E C j c idx marks A g u v A'
 (v0:derives G(Le V z))(w0:derives G(Le W z))
 (r0:derives G(Le(receiver z)U))(t0:derives G(Le(receiver z)T))(x0:derives G(Le(receiver z)X))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model T P(Succ U)L))
 (lm:derives G(CertificateLabels.model LV LH))(xm:derives G(CertificateLabels.model X O))
 (room:Install.fit G z(VariableEndpoint.visible n D E C j g))
 (decl:derives G(fact P(Succ U)Code[C]))
 (wf:derives G(VariablePremises.wf T L(Succ n)(ext D C)(ext E j)))
 (source:derives G(CertificateLabels.paired LV LH V H n D E c(var idx)marks A g))
 (s1:derives G(graph W R Zero(var idx)u))(s2:derives G(graph W R Zero marks v))
 (s3:derives G(graph W R Zero A A')):
 derives G(Result.proof_at X O T L(Succ n)(ext D C)(ext E j)c u v A' g).
Proof.
 eapply(Allocated.scratch G(Schedule.middle(start z))(Schedule.shifts(start z)));intros J f m M N mid high.
 unfold Schedule.middle,Schedule.shifts,start in mid,high;rewrite !ArithmeticTermTowerBounds.iterate_rename in mid,high.
 pose(a:=Carrier.params(rn f V)(rn f H)(rn f W)(rn f R)(rn f z)M N(rn f U)(rn f P)(rn f T)(rn f L)).
 pose proof(m _ r0)as r1;pose proof(m _ t0)as t1;pose proof(m _ x0)as x1;cbn[rename_formula]in r1,t1,x1;rewrite receiver_ren in r1,t1,x1.
 assert(F:derives J(funded a)).
 { apply Carrier.ready;[exact(m _ v0)|exact(m _ w0)|exact r1|exact t1|].
   pose proof(m _ raw)as r;pose proof(m _ dst)as p;rewrite model_rename in r,p.
   pose proof(m _ old)as h;pose proof(m _ six)as l;rewrite TypingViews.model_ren in h,l.
   exact(and_intro _ _ _ h(and_intro _ _ _ r(and_intro _ _ _ mid(and_intro _ _ _ high(and_intro _ _ _ p l))))). }
 pose proof(m _ source)as q;rewrite Result.pair_ren in q;unfold var in q;rewrite ArithmeticArgumentPruning.unary_rename in q.
 pose proof(m _ wf)as well;rewrite VariablePremises.wf_ren in well;unfold ext in well;rewrite !ArithmeticBinaryConstructors.binary_rename in well.
 pose proof(m _ decl)as code;rewrite fact_rename in code.
 pose proof(m _ lm)as lab;pose proof(m _ xm)as out;rewrite Conversion.labels_ren in lab,out.
 pose proof(m _ s1)as d1;pose proof(m _ s2)as d2;pose proof(m _ s3)as d3;rewrite graph_ren in d1,d2,d3;
 unfold var in d1;rewrite ArithmeticArgumentPruning.unary_rename in d1.
 pose proof(Conversion.mapped_fit _ _ _ _ _ m room)as fits;unfold VariableEndpoint.visible,ext in fits;cbn[map]in fits;rewrite !ArithmeticBinaryConstructors.binary_rename in fits.
 rewrite Result.proof_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply(VariableEndpoint.weaken J a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F lab out x1 r1);[|exact code|exact well|exact q|exact(old_shift _ a _ _ F d1)|exact(old_shift _ a _ _ F d2)|exact(old_shift _ a _ _ F d3)].
 intros t occ;eapply transitive;[apply fits;exact occ|].
 change(derives J(Le(rn f z)(ArithmeticTermTowerBounds.iterate 576(rn f z))));apply ArithmeticTermTowerBounds.increasing.
Qed.
Print Assumptions variable.
