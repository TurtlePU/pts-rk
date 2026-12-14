(** At the original positive-grade source, every remaining firing lambda
    has a binary body. The actual suffix and its paid cursor are retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticApplicationResidualCases ArithmeticProjectedRawInput
 ArithmeticTypedSourceParallelContractum ArithmeticSelectedSourceHistories ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceTypedEndpoint ArithmeticSourceModelWitnesses
 ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax ArithmeticCapturedApplicationOrigin ArithmeticCapturedSourceApplication ArithmeticCapturedDependentApplication ArithmeticGuardedTimedApplication
 ArithmeticGuardedJointCursor ArithmeticRankOneApplicationCases ArithmeticFusedHigherFiringShapes ArithmeticFusedHigherLeafRule.
Module ArithmeticFusedHigherLeafCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation hist:=ArithmeticCapturedApplicationOrigin.history.
Local Ltac lift m h name law:=pose proof (m _ h) as name;rewrite law in name.
Definition remaining G (e:nat->term)p q n r u F V X:=forall J g k z f a ann kind s t,mv G J g->sc J (rn g n)f->sc J (rn g n)a->sc J (rn g n)z->
 derives J (cap (ren g p)(ren g q)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)k z f a)->
 derives J (cursor (rn g(e 3))(rn g(e 4))(rn g(e 5))(rn g(e 6))(rn g n)k f a)->derives J (Eq f(lam ann (binary (ArithmeticBinaryConstructors.tag kind)s t)))->derives J (rename_formula g X).
Definition under_node G e p q n r u F V X J g (m:mv G J g)(node:remaining G e p q n r u F V X):
 remaining J (ren g e)(ren g p)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rename_formula g X).
Proof.
 intros K l k z f a ann kind s t ml sf sa sz old clock shape;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !ArithmeticEquality.rename_term_comp in sf,sa,sz;unfold ren in clock;repeat rewrite ArithmeticEquality.rename_term_comp in clock.
 eapply (node K (fun i=>l(g i))k z f a ann kind s t (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m ml) sf sa sz);[|exact clock|exact shape].
 eapply (eq_rect _ (derives K)old);unfold cap,ArithmeticParallelPassViewSyntax.beta,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ArithmeticParallelPassViewSyntax.radius,ren;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))(pos:derives G (Le (Succ Zero)(p 12)))
 (node:remaining G e (shr v q)(shr v q0)(p 2)(p 12)u F V (endpt (at_model b)(p 2)(p 3)u z(p 13))):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedTimedApplication.literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K _ O E P0 HF HA pos).
 - exact (ArithmeticCapturedDependentApplication.ordinary children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K O E P0 HF HA).
 - intros J g k0 z0 f0 a0 m sf sa sz old clock.
   eapply (ArithmeticFusedHigherFiringShapes.firing J (ren g(shr v q))(rn g(p 2))f0 a0 z0 _ sf (and_left _ _ _ (and_right _ _ _ old))).
   + intros L l ann bit name ml leaf0;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
     pose (gl:=fun i=>l(g i));pose (mg:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m ml).
     pose (o2:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg O).
     pose proof (mg _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
     lift mg P0 mp ArithmeticParallelPassBounds.ready_rename;lift mg HF hf ArithmeticSelectedSourceHistories.seen_ren;lift mg HA ha ArithmeticSelectedSourceHistories.seen_ren.
     eapply (ArithmeticFusedHigherLeafRule.returned children L bit ann name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(ren gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l k0)(rn l z0)(rn l f0)(rn l a0) o2 eq mp hf ha);[|exact leaf0].
     pose (lsf:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sf);pose (lsa:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sa);pose (lsz:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sz).
     lift ml old cc ArithmeticRankOneApplicationCases.capture_ren.
     change (hist L (rn gl v)(ren gl q)(ren gl q0)(rn gl(p 2))(rn gl(p 12))(rn gl u)(rn gl F)(rn gl V)(rn l k0)(rn l z0)(rn l f0)(rn l a0)).
     constructor.
     1-3:unfold gl;rewrite <-(ArithmeticEquality.rename_term_comp (p 2) l g);first [exact lsf|exact lsa|exact lsz].
     rewrite <-ArithmeticCapturedApplicationOrigin.reconvert;eapply (eq_rect _ (derives L)cc);unfold cap,ArithmeticParallelPassViewSyntax.beta,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ArithmeticParallelPassViewSyntax.radius,ren;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
   + intros L l ann kind s t ml compound.
     pose (up:=under_node G e (shr v q)(shr v q0)(p 2)(p 12)u F V _ J g m node).
     lift ml old cc ArithmeticRankOneApplicationCases.capture_ren;lift ml clock clk ArithmeticGuardedJointCursor.cursor_ren.
     exact (up L l (rn l k0)(rn l z0)(rn l f0)(rn l a0) ann kind s t ml (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sf)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sa)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sz) cc clk compound).
Qed.
End ArithmeticFusedHigherLeafCases.
Print Assumptions ArithmeticFusedHigherLeafCases.application.
