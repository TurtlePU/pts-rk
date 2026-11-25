(** Read the interface of a second lambda exposed by a certified inner
    beta. The old binder view is taken at the true inner function body;
    the new view may be the next enclosing site's independent observation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticUniformStampObservers
 ArithmeticUniformLambdaView ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticStampCopySupply
 ArithmeticSelectedStampProgram ArithmeticGuardedContractumAmbient ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticFusedSymbolicRetainedGrades
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicNestedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation mark:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation part:=ArithmeticUniformLambdaView.parts.
Local Abbreviation frm:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation mod0:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticOccurrenceCopyCarrier.fields.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition compare G p s r d old P cb out D t B u q e g al bl ag bg dom ah bh ll rr la lg ld lh lf
 (F:frm G p old s d r P)(A:derives G (align s r))(tb:derives G (mod0 cb))(action:derives G (cp cb Zero (r 6)(r 7)(r 3)(r 11)(r 9) out))
 (pre:derives G (Eq (r 3)(lam D t)))(post:derives G (Eq (r 9)(lam B u)))
 (input:derives G (part p d (Succ(s 1)) D t (r 11)(r 13) ll rr la lg ld lh lf))
 (Q:derives G (models q))(result:derives G (part q e (s 1) B u out g al bl ag bg dom ah bh)):derives G (And (Eq ld dom)(Eq lg bg)).
Proof.
 pose (P0:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose (current:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F).
 assert (move0:derives G (cp cb Zero (r 6)(r 7)(lam D t)(r 11)(lam B u) out)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact action]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact action]];
   repeat first [split|exact tt|apply eq_reflexivity|assumption]. }
 assert (sel:derives G (ArithmeticSelectedStampProgram.selected (p 9)(guard p)(Succ(s 1)) Zero (lam D t)(r 11)(s 7))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact current];
   repeat first [split|exact tt|apply eq_reflexivity|exact pre|apply symmetry;eapply and_left;exact A]. }
 pose (arg:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F)).
 eapply (ArithmeticFusedSymbolicRetainedGrades.through G p q cb d (s 1)(r 6)(r 7)(s 7)(r 8)(Succ(s 1)) D t (r 11)(r 13) ll rr la lg ld lh lf e (s 1) B u out g al bl ag bg dom ah bh Zero);
 [exact P0|exact Q|exact tb|exact arg|exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ F)|exact input|exact result|exact move0|exact sel].
Qed.
Theorem read G p s r d old P C out hf D t B u q e g al bl ag bg dom ah bh Z
 (F:frm G p old s d r P)(A:derives G (align s r))(K:derives G (cert (worker p s r d) C out hf))
 (pre:derives G (Eq (r 3)(lam D t)))(post:derives G (Eq (r 9)(lam B u)))
 (Q:derives G (models q))(result:derives G (part q e (s 1) B u out g al bl ag bg dom ah bh))
 (go:forall J f ll rr la lg ld lh lf,ext G J f->derives J (part (ren f p)(rn f d)(Succ(rn f(s 1)))(rn f D)(rn f t)(rn f(r 11))(rn f(r 13)) ll rr la lg ld lh lf)->
 derives J (And (Eq ld (rn f dom))(Eq lg (rn f bg)))->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (pm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (returned:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F).
 pose (body0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ returned))).
 assert (body:derives G (row p d (Succ(s 1))(lam D t)(r 11)(r 13)(r 16))) by
 (eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity|apply eq_reflexivity|exact pre|exact body0]).
 pose (W:=worker p s r d);pose (cb:=box (r 0)(r 1)(ArithmeticStampCopySupply.copy_cap W) C).
 assert (tables:derives G (mod0 cb)) by (apply and_intro;[exact (ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ F)|eapply and_left;exact K]).
 assert (action:derives G (cp cb Zero (r 6)(r 7)(r 3)(r 11)(r 9) out)) by (apply and_intro;[exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ F)|eapply and_left;eapply and_right;exact K]).
 eapply (ArithmeticUniformLambdaView.observe G p d (Succ(s 1)) D t (r 11)(r 13)(r 16));[exact pm|exact body|].
 intros J f ll rr la lg ld lh lf mv view;eapply (go J f ll rr la lg ld lh lf mv view).
 pose proof (mv _ pre) as orig;pose proof (mv _ post) as dest;cbn [rename_formula] in orig,dest;rewrite ArithmeticBinaryConstructors.binary_rename in orig,dest.
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ result) as rr0;rewrite ArithmeticUniformLambdaView.parts_ren in rr0.
 pose proof (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mv F) as ff.
 pose proof (mv _ tables) as tb;rewrite ArithmeticOccurrenceCopyDescent.models_ren in tb.
 pose proof (mv _ action) as ac;rewrite ArithmeticOccurrenceCopyDescent.move_ren in ac.
 eapply (compare J (ren f p)(ren f s)(ren f r)(rn f d) old (ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(ren f cb)(rn f out)(rn f D)(rn f t)(rn f B)(rn f u)(ren f q)(rn f e)(rn f g)(rn f al)(rn f bl)(rn f ag)(rn f bg)(rn f dom)(rn f ah)(rn f bh) ll rr la lg ld lh lf);
 [exact ff|exact (mv _ A)|exact tb|exact ac|exact orig|exact dest|exact view|exact qq|exact rr0].
Qed.
End ArithmeticFusedSymbolicNestedReturn.
Print Assumptions ArithmeticFusedSymbolicNestedReturn.read.
