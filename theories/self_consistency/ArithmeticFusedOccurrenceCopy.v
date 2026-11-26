(** A physical beta copy preserves the occurrence of the original callee
    body. The callee may already have traversed substitutions and sweeps.
    Project the actual returned lambda and append the substitution recorded
    by this firing, using the same stamp as the contracted worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticSelectedStampWitness ArithmeticRankStampWitness
 ArithmeticLambdaGradeDecoration ArithmeticTypedEnvironmentSyntax ArithmeticTypedRetainedRoute
 ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRoutes
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticSharedApplicationReturn
 ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassBeta ArithmeticLiftedCopyBridge
 ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply
 ArithmeticUniformStampObservers ArithmeticCallBounds ArithmeticFusedSymbolicSelectedFire ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation extend:=(binary GExtend).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live. Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier. Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation decorate:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append. Local Abbreviation typed:=ArithmeticLambdaGradeDecoration.typed.
Local Abbreviation marked:=ArithmeticLambdaGradeDecoration.marked.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in field u].

Definition actual G p q fp init z B H d old s r P A C l h
 (space:derives G (shared p fp init z B H))(S:site G (decorate A) p q d (op old) s (r 9))
 (D:derives G (edges q old s r))(F:frame G p old s d r P)(cp:derives G (cert (worker p s r d) C l h)):
 derives G (move (box fp) Zero (r 6)(r 7)(r 3)(r 11)(r 9) l).
Proof.
 pose (ready:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose (eqs:=ArithmeticLiftedCopyBridge.raw_equations _ _ _ _ _ _ ready D).
 eapply (ArithmeticOccurrenceCopyCarrier.transfer G (ArithmeticSharedApplicationReturn.observers p)); [field space|].
 apply and_intro.
 - eapply ArithmeticLiftedPassBeta.switch;[eapply and_right;exact eqs|eapply and_left;exact eqs|exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ F)].
 - exact (ArithmeticLiftedCopyBridge.fixed _ _ _ _ _ _ _ _ _ _ _ ready D F cp).
Defined.

(** The last digit of the body's route uses this redex's argument and its
    actual label. The annotation route has the given operator's sweep word. *)
Definition copied X fp z m w n D A t C i j l r v (s a:fs) label E:=
 And (Eq i (a 14))
 (And (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Succ n)(extend D A)t C)
 (And (payload X (Succ n)(extend D A)t j r v)
 (And (live fp z (Succ m) w n A l (s 1)(a 2)(a 10))
 (live fp z (Succ(Succ m))(append (width z)(Succ m) E Zero (a 6)(a 7)) (Succ n)t r (s 1)(a 9)label)))).

Theorem at_firing G X p q fp init z H n D A t C g i j l h tag v c ai bj m w d old s r P pred C0 label fl Z
 (space:derives G (shared p fp init z (carrier(obs X)) H))
 (clock:derives G (Le (Succ(Succ m)) H))
 (source:derives G (typed X n D A t C c g ai i bj j))
 (stamp:derives G (marked X n D A t g i j l h tag v))
 (operator:derives G (live fp z m w n (lam A t)(bind g i l tag)(s 1)(s 2)(s 4)))
 (S:site G (decorate pred) p q d (op old) s (r 9))(D0:derives G (edges q old s r))
 (children:derives G (call (decorate pred) p d old s r))(F:frame G p old s d r P)
 (cp:derives G (cert (worker p s r d) C0 label fl))
 (go:forall K f E,ext G K f->derives K (copied (ren f X)(rs f fp)(rn f z)(rn f m)(rn f w)
 (rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f i)(rn f j)(rn f l)(rn f tag)(rn f v)
 (rs f s)(rs f r)(rn f label) E)->derives K (rename_formula f Z)): derives G Z.
Proof.
 pose (sup:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose (left:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ children)).
 pose (time:=ArithmeticCallBounds.forget_successor _ _ _ clock).
 pose (after:=ArithmeticOccurrenceRouteLive.sweep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ space) time operator
   (ArithmeticSharedApplicationReturn.graph _ _ _ _ _ _ _ _ _ _ _ _ space left)).
 pose (copy:=actual _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ space S D0 F cp).
 pose (ret:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F).
 eapply (ArithmeticTypedRetainedRoute.component G X p fp init z H n D A t C g i j l h tag v c ai bj
  (Succ m) w (s 1)(r 2)(r 3)(r 4)(s 6)(r 10)(r 11)(r 14) p d (r 12)(r 13)(r 15)(r 16)).
 - exact space.
 - do 3 eapply and_right;exact sup.
 - exact stamp.
 - exact source.
 - exact time.
 - exact after.
 - exact ret.
 - intros K f E mv header evidence.
   apply (go K f E mv);unfold copied;apply and_intro;[field evidence|apply and_intro;[field evidence|apply and_intro;[field evidence|apply and_intro;[field evidence|]]]].
   pose proof (mv _ copy) as trans;rewrite ArithmeticOccurrenceCopyDescent.move_ren in trans.
   pose proof (mv _ (and_left _ _ _ space)) as funds0.
   eapply ArithmeticOccurrenceRouteLive.copy;[|exact (mv _ clock)|field evidence|exact trans].
   rewrite ArithmeticFusedSymbolicSelectedFire.funds_ren in funds0;exact funds0.
Qed.
End ArithmeticFusedOccurrenceCopy.
Print Assumptions ArithmeticFusedOccurrenceCopy.at_firing.
