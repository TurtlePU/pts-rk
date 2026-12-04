(** Weaken an arbitrary paired certificate through a younger declaration.
    All three raw Shift rows are supplied by the original caller. Only
    the receiving six-rule WF is needed for the new declaration. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticRawExponentBudget ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptSignedShift Require Allocated Schedule.
From ManuscriptErasureShift Require Import Carrier Clause.
From ManuscriptOperandWeakening Require Result Install Conversion.
From ManuscriptOperandConstructors Require Receiver.
From ManuscriptOperandInsertion Require TelescopePrice.
From ManuscriptProbeTelescope Require ContextSize.
From ManuscriptOperandWalk Require WalkState Funded.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Definition budget z:=Add(ArithmeticPairSquaring.square z)(TelescopePrice.ceiling z).
Definition width z:=Carrier.receiver(budget z).
Lemma floor G z:derives G(Le z(budget z)).
Proof. eapply transitive;[apply ArithmeticPairSquaring.lower|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma budget_ren z f:rn f(budget z)=budget(rn f z).
Proof. unfold budget;cbn[rename_term];rewrite WalkState.ceiling_ren;reflexivity. Qed.
Lemma width_ren z f:rn f(width z)=width(rn f z).
Proof. unfold width;rewrite Receiver.receiver_ren,budget_ren;reflexivity. Qed.
Lemma bound G z:derives G(Le(width z)(ArithmeticTermTowerBounds.iterate 1024 z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(budget(Var 0))G(fun _=>z)z(fun _=>reflexive _ _))as h.
 unfold budget,TelescopePrice.ceiling,ContextSize.ceiling in h;cbn[subst_term]in h;rewrite ArithmeticRawExponentBudget.exponent_subst in h.
 change(derives G(Le(ArithmeticTermTowerBounds.iterate 832(budget z))(ArithmeticTermTowerBounds.iterate(832+192)z))).
 rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem younger G V H W R z U P T L LV LH X O n D E C j c s h A g u v A'
 (v0:derives G(Le V z))(w0:derives G(Le W z))
 (r0:derives G(Le(width z)U))(t0:derives G(Le(width z)T))(x0:derives G(Le(width z)X))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model T P(Succ U)L))
 (lm:derives G(CertificateLabels.model LV LH))(xm:derives G(CertificateLabels.model X O))
 (room:Install.fit G z[C;j;ext D C;ext E j])
 (wf:derives G(VariablePremises.wf T L(Succ n)(ext D C)(ext E j)))
 (source:derives G(CertificateLabels.paired LV LH V H n D E c s h A g))
 (s1:derives G(graph W R Zero s u))(s2:derives G(graph W R Zero h v))(s3:derives G(graph W R Zero A A')):
 derives G(Result.proof_at X O T L(Succ n)(ext D C)(ext E j)c u v A' g).
Proof.
 eapply(Allocated.scratch G(Schedule.middle(start(budget z)))(Schedule.shifts(start(budget z))));intros J f m M N mid high.
 unfold Schedule.middle,Schedule.shifts,start in mid,high;rewrite !ArithmeticTermTowerBounds.iterate_rename in mid,high.
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in mid;repeat rewrite ArithmeticTermTowerBounds.iterate_rename in high;repeat rewrite budget_ren in mid;repeat rewrite budget_ren in high.
 pose(a:=Carrier.params(rn f V)(rn f H)(rn f W)(rn f R)(budget(rn f z))M N(rn f U)(rn f P)(rn f T)(rn f L)).
 pose proof(m _ r0)as r1;pose proof(m _ t0)as t1;pose proof(m _ x0)as x1;cbn[rename_formula]in r1,t1,x1;rewrite width_ren in r1,t1,x1.
 assert(F:derives J(funded a)).
 { apply Carrier.ready;[exact(transitive _ _ _ _ (m _ v0)(floor _ _))|exact(transitive _ _ _ _ (m _ w0)(floor _ _))|exact r1|exact t1|].
   pose proof(m _ raw)as r;pose proof(m _ dst)as p;rewrite model_rename in r,p.
   pose proof(m _ old)as h0;pose proof(m _ six)as l;rewrite TypingViews.model_ren in h0,l.
   exact(and_intro _ _ _ h0(and_intro _ _ _ r(and_intro _ _ _ mid(and_intro _ _ _ high(and_intro _ _ _ p l))))). }
 pose proof(m _ source)as q;rewrite Result.pair_ren in q.
 pose proof(m _ wf)as well;rewrite VariablePremises.wf_ren in well;unfold ext in well;rewrite !ArithmeticBinaryConstructors.binary_rename in well.
 pose proof(m _ lm)as lab;pose proof(m _ xm)as out;rewrite Conversion.labels_ren in lab,out.
 pose proof(m _ s1)as d1;pose proof(m _ s2)as d2;pose proof(m _ s3)as d3;rewrite graph_ren in d1,d2,d3.
 pose proof(Conversion.mapped_fit _ _ _ _ _ m room)as fit;cbn[map]in fit;unfold ext in fit;rewrite !ArithmeticBinaryConstructors.binary_rename in fit.
 rewrite Result.proof_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply(Funded.weaken J a _ _ _ _ (rn f z)(budget(rn f z)) _ _ _ _ _ _ _ _ _ _ _ _ _ F lab out x1 r1(m _ v0)).
 - apply ArithmeticDigitBounds.extend_left.
 - apply ArithmeticAdditionCancellation.extend_right.
 - change(derives J(Le(ArithmeticTermTowerBounds.iterate 256(budget(rn f z)))(ArithmeticTermTowerBounds.iterate 576(budget(rn f z))))).
   apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact fit.
 - exact well.
 - exact q.
 - exact d1.
 - exact d2.
 - exact d3.
Qed.
Print Assumptions bound.
Print Assumptions younger.
