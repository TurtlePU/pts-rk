(** A physical beta using the two original occurrence readings: the
    caller's application node and its returned function. The allocated
    certificate then transports either kind of reading from the true
    body/argument sources through that same contractum. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformSweepSite
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticRankStampWitness ArithmeticSelectedStampWitness
 ArithmeticOccurrenceRouteSteps ArithmeticSharedApplicationReturn ArithmeticFusedSymbolicInnerApplication ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyFlow ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedOccurrenceCopyApplicationView ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyFiring.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges. Local Abbreviation decorate:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation caller:=ArithmeticFusedOccurrenceCopyApplicationView.reading. Local Abbreviation callee:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation request:=ArithmeticFusedOccurrenceCopyRoot.requested. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared. Local Abbreviation carrier X:=(ArithmeticRankStampWitness.carrier(ArithmeticSelectedStampWitness.obs X)).
Theorem compare G w p q N i j A d old s r P (W:derives G(model w))
 (parent:derives G(caller w N (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))i j))
 (child:derives G(callee(pars p)(s 1)(lam(r 2)(r 3))(r 4)i j))
 (S:site G A p q d(op old)s(r 9))(F:frame G p old s d r P):derives G(align s r).
Proof.
 pose (pr:=ArithmeticFusedOccurrenceCopyApplicationView.at_site G w p q N i j A d old s (r 9)W parent S).
 pose (fn:=ArithmeticFusedOccurrenceCopyInterfaceUse.finish G p (s 1)(r 2)(r 3)(r 4)i j d(s 1)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
 (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F) child (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F)).
 apply and_intro;eapply transitivity;[apply symmetry;eapply and_left;exact pr|eapply and_left;exact fn|apply symmetry;eapply and_right;exact pr|eapply and_right;exact fn].
Qed.
Definition next G p fp (s r:fs) l:=forall bit w N i j,derives G(model w)->
 derives G(request bit w N (r 3)(r 11)i j)->
 derives G(Imp(picked(box fp)Zero(r 3))(request bit(pars p)(s 1)(r 6)(r 7)i j))->
 derives G(request bit(pars p)(s 1)(r 9)l i j).
Theorem advance G X w p q fp init z H N i j A d old s r P Z
 (W:derives G(model w))(space:derives G(shared p fp init z (carrier X) H))
 (parent:derives G(caller w N (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))i j))
 (child:derives G(callee(pars p)(s 1)(lam(r 2)(r 3))(r 4)i j))
 (S:site G(decorate A)p q d(op old)s(r 9))(D:derives G(edges q old s r))(F:frame G p old s d r P)
 (go:forall K f C l h,ext G K f->derives K(cert(ren f(worker p s r d))C l h)->
 derives K(post(ren f p)(ren f s)(ren f r)(rn f d)l h)->next K (ren f p)(ren f fp)(ren f s)(ren f r)l->derives K(rename_formula f Z)):
 derives G Z.
Proof.
 pose (comp:=compare G w p q N i j (decorate A)d old s r P W parent child S F).
 eapply (ArithmeticUniformSweepBeta.advance G p old s d r P Z F comp);intros K f C l h mv cp step.
 apply (go K f C l h mv cp step);intros bit fresh cap I J O body arg.
 pose proof (mv _ space) as room;rewrite (ArithmeticFusedSymbolicInnerApplication.shared_ren X) in room.
 pose proof (mv _ D) as ed;rewrite ArithmeticLiftedPassEdges.call_edges_ren in ed.
 pose proof (mv _ comp) as eqs;change (derives K(align(ren f s)(ren f r))) in eqs.
 rewrite (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f)) in cp.
 pose (event:=ArithmeticFusedOccurrenceCopyFlow.Firing K (ren f fp)(ren f p)(ren f q)(ren f s)(ren f r)(rn f d)old
 (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) A (ren f init)(rn f z)(carrier (ArithmeticSelectedStampWitness.ren f X))(rn f H) C l h
 room (ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ mv S) ed (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mv F) eqs cp).
 exact (ArithmeticFusedOccurrenceCopyRoot.firing_root K bit (ren f fp) fresh event cap I J O body arg step).
Qed.
End ArithmeticFusedOccurrenceCopyFiring.
Print Assumptions ArithmeticFusedOccurrenceCopyFiring.advance.
