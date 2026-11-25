(** Recover the whole caller product history at the funded source.  Its
    endpoint is fixed by the two independently observed component scripts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds
 ArithmeticGreedyProductGrades ArithmeticGreedyProductProjection ArithmeticGreedyBetaInterfaces ArithmeticFusedHigherComponentScripts ArithmeticFusedSymbolicPlateauSweep
 ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicReadPath ArithmeticGuardedSubstitutionSweep ArithmeticSubstitutionCrossModel ArithmeticNormalHistorySyntax
 ArithmeticParallelPassObservation ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps ArithmeticProjectedClassifierHistory
 ArithmeticProjectedSweepTerms ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceImages ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticParallelPassBounds ArithmeticParallelPassModels
 ArithmeticTypedSourceParallelContractum ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourcePremiseInduction ArithmeticDomainSyntax.
Module ArithmeticFusedHigherProductInterface.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation readings:=ArithmeticFusedHigherComponentScripts.readings.
Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition move G Q q n D A B a b ca av cb bv r L H J f (m:mv G J f)(rd:readings G Q q n D A B a b ca av cb bv r L H):
 readings J (rename_parameters f Q)(ren f q)(rn f n)(rn f D)(rn f A)(rn f B)(rn f a)(rn f b)(rn f ca)(rn f av)(rn f cb)(rn f bv)(rn f r)(rn f L)(rn f H).
Proof.
 destruct rd as [x y];constructor;[exact (ArithmeticGreedyProductGrades.move_read _ _ _ _ _ _ _ _ _ _ _ J f m x)|].
 pose (z:=ArithmeticGreedyProductGrades.move_read _ _ _ _ _ _ _ _ _ _ _ J f m y);rewrite binary_rename in z;exact z.
Defined.
Definition assemble G Q p q n D A B a b ca av cb bv r L H y T (mp:derives G (frame p))
 (root:derives G (hist (p 0)(p 5)n (pi A B) y r T))(rd:readings G Q q n D A B a b ca av cb bv r L H):
 interface G p n D A B (pi a b) r T a b av bv.
Proof.
 destruct rd as [dom cod].
 destruct dom as [mq fr na da ha];destruct cod as [mc fc nb db hb].
 pose proof (ArithmeticGreedyProductProjection.endpoint G p q q n A B y a b r T L H mp fr fc root ha hb) as eq.
 exact (ArithmeticGreedyBetaInterfaces.Interface _ _ _ _ _ _ _ _ _ _ _ _ _ mp
   (ArithmeticFusedSymbolicPlateauSweep.rename_history G p n (pi A B)(pi A B)y(pi a b)r T (eq_reflexivity _ _)eq root)
   Q q ca r L (ArithmeticGreedyProductGrades.Read _ _ _ _ _ _ _ _ _ _ _ mq fr na da ha)
   Q q cb r H (ArithmeticGreedyProductGrades.Read _ _ _ _ _ _ _ _ _ _ _ mc fc nb db hb)).
Defined.
Definition output G n D A B a b av bv r Z:=forall J f q T,mv G J f->
 interface J q (rn f n)(rn f D)(rn f A)(rn f B)(pi (rn f a)(rn f b))(rn f r) T (rn f a)(rn f b)(rn f av)(rn f bv)->
 derives J (rename_formula f Z).
Theorem funded G e w r v p Q q n D x srcD f U V W R term A B a b ca av cb bv L H Z
 (win:ArithmeticProjectedSweepWindow.paid G e w r v)(ready0:derives G (ready (dst v)p))(m:derives G (conditions(at_model w)))
 (nx:derives G (nf (at_model w)n x))(ty:derives G (typed (at_model w)(Succ n)srcD f (pi U V)))
 (bx:derives G (Le x (it 21 (src w))))(mr:derives G (mod W R))(choice:derives G (raw W R (pi U V)x term))(shape:derives G (Eq term (pi A B)))
 (rd:readings G Q q n D A B a b ca av cb bv r L H)(go:output G n D A B a b av bv r Z):derives G Z.
Proof.
 eapply (ArithmeticProjectedClassifierHistory.classifier G e w r v p (at_model w)n Zero x srcD f (pi U V) Z win ready0
   (ArithmeticTypedSourceTransfer.joint _ _ m)(ArithmeticTypedSourceTransfer.joint _ _ m)nx ty (zero _ _) bx).
 intros J g y z T ext value path;destruct value as [T0 model0 result scope bound].
 pose proof (ext _ mr) as mr0;rewrite model_rename in mr0.
 pose proof (ext _ choice) as rw;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in rw.
 pose proof (ext _ shape) as sh;cbn [rename_formula] in sh;rewrite binary_rename in sh.
 pose (match0:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ model0 mr0 result rw).
 pose proof (ext _ ready0) as ready1;rewrite ArithmeticParallelPassBounds.ready_rename in ready1.
 pose (fr:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ ready1).
 pose (pass:=shr (rn g(dst v))(act g p)).
 eapply (go J g pass T ext).
 eapply (assemble J (rename_parameters g Q)pass(ren g q)(rn g n)(rn g D)(rn g A)(rn g B)(rn g a)(rn g b)
    (rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g r)(rn g L)(rn g H) z T fr).
 - eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history J pass (rn g n)y(pi (rn g A)(rn g B)) z z (rn g r) T);
   [eapply transitivity;[exact match0|exact sh]|apply eq_reflexivity|eapply and_left;exact path].
 - exact (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ext rd).
Qed.
Theorem literal G e ma mb mc mr md i k w p wa wc wt wx v q j h u z
 Q qp f U V t depth old term A B lift a b ca av cb bv L H Z
 (O:obs G e ma mb mc mr md i k w p wa wc wt wx v q j h u z)
 (ty:derives G (typed (at_model w)(Succ(p 2))(xt(p 3)(wa 7)) f (pi U V)))
 (symbolic:prod G (p 2)(wx 7)t U V depth old term A B lift)
 (rd:readings G Q qp (p 2)(p 3) A B a b ca av cb bv (p 12) L H)
 (go:output G (p 2)(p 3) A B a b av bv (p 12) Z):derives G Z.
Proof.
 pose (win:=ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [m mq inc ps pn rs rr nn dd].
 destruct O as [[tr orig bg rg da dc dt dx] gr df fr whole c0].
 assert (nx:derives G (nf (at_model w)(p 2)(wx 7))) by
  (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dx).
 assert (bx:derives G (Le (wx 7)(it 21 (src w)))).
 { eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal [p 2;wx 7] 1 nx)|].
   eapply transitive;[exact (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ win)|apply ArithmeticTermTowerBounds.increasing]. }
 destruct symbolic as [edge shape shift fst snd].
 destruct edge as [W R m0 raw0 choice r0 r1 r2 r3 r4 r5 r6 r7 std c cost red].
 eapply (ArithmeticParallelPassModels.all_tables G (dst v) Z);intros J g pass M _ ready0.
 eapply (funded J (ArithmeticSourcePremiseInduction.acted g e)(moved g w)(rn g(p 12))(rn g v)pass(rename_parameters g Q)(ren g qp)
    (rn g(p 2))(rn g(p 3))(rn g(wx 7))(rn g(xt(p 3)(wa 7)))(rn g f)(rn g U)(rn g V)(rn g W)(rn g R)(rn g term)
    (rn g A)(rn g B)(rn g a)(rn g b)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g L)(rn g H)).
 - exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ M win).
 - unfold dst in ready0;rewrite ArithmeticTermTowerBounds.iterate_rename in ready0;exact ready0.
 - pose proof (M _ m) as a0;rewrite conditions_rename,at_model_rename in a0;exact a0.
 - pose proof (M _ nx) as n0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,at_model_rename in n0;exact n0.
 - pose proof (M _ ty) as c1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,(binary_rename TPi),at_model_rename in c1;exact c1.
 - pose proof (M _ bx) as b0;cbn [rename_formula] in b0;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in b0;exact b0.
 - pose proof (M _ m0) as mw;rewrite model_rename in mw;exact mw.
 - pose proof (M _ choice) as t0;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,binary_rename in t0;exact t0.
 - pose proof (M _ shape) as s0;cbn [rename_formula] in s0;rewrite binary_rename in s0;exact s0.
 - exact (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M rd).
 - intros K l q0 T ml iface;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in iface.
   exact (go K (fun n=>l(g n)) q0 T (ArithmeticSourceStageSelection.compose _ _ _ _ _ M ml)iface).
Qed.
End ArithmeticFusedHigherProductInterface.
Print Assumptions ArithmeticFusedHigherProductInterface.funded.
Print Assumptions ArithmeticFusedHigherProductInterface.literal.
