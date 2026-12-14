(** Arbitrary captured sort and variable bodies at the original source.
    Its actual argument may be a lambda of any grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNumericConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourceBetaCommonRoom ArithmeticSourceTypedEndpoint ArithmeticCapturedIntermediate ArithmeticCapturedSourceApplication ArithmeticCapturedApplicationOrigin ArithmeticSelectedSourceHistories
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticNeutralLiteralEndpoint ArithmeticFusedHigherLeafNormal ArithmeticCapturedGeneratedHeads ArithmeticReadbackParallelLeaves ArithmeticTreeDeductions ArithmeticGuardedCapturedNeutralNormal ArithmeticTermTowerBounds ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticCapturedDependentApplication
 ArithmeticGuardedJointHistoryBudget ArithmeticGuardedSourceChildTyping ArithmeticFusedHigherSelectedSource.
Module ArithmeticFusedHigherLeafRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar). Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation history:=ArithmeticCapturedApplicationOrigin.history. Local Abbreviation one:=(Succ Zero).
Local Ltac lift m h name law:=pose proof (m _ h) as name;rewrite law in name.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in get u].
Local Ltac near H:=first [get H|let u:=constr:(and_left _ _ _ H) in get u|let u:=constr:(and_right _ _ _ H) in near u].
Local Abbreviation leaf:=ArithmeticReadbackParallelLeaves.leaf. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation room:=ArithmeticGuardedCapturedNeutralNormal.room.
Definition shape (variable:bool) F A c:=Eq F(lam A(leaf variable c)).
Lemma shape_ren v F A c g:rename_formula g (shape v F A c)=shape v (rn g F)(rn g A)(rn g c).
Proof. unfold shape;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticReadbackParallelLeaves.leaf_rename;reflexivity. Qed.
Definition heads G P Z v n D F V u z gr variable dom name (E:derives G (shape variable F dom name)):
 ArithmeticCapturedGeneratedHeads.obligations G P Z v n D F V u z gr.
Proof.
 intros J g Q aa bb ca av cb bv body m _ _ terminal K l x h y j ml _ L q k a b mq node.
 lift m E es shape_ren. pose (eq:=ArithmeticBinaryConstructors.binary_second J TLam _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ terminal) es)).
 pose proof (ml _ eq) as e1;cbn [rename_formula] in e1;rewrite ArithmeticReadbackParallelLeaves.leaf_rename in e1.
 pose proof (mq _ e1) as e2;cbn [rename_formula] in e2;rewrite ArithmeticReadbackParallelLeaves.leaf_rename in e2.
 apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct L (if variable then TVar else TSort)(ArithmeticBinaryConstructors.tag k));[destruct variable,k;discriminate|eapply transitivity;[apply symmetry;exact e2|exact node]].
Qed.
Theorem returned (child:ArithmeticCapturedSourceApplication.child_cases) G variable dom name e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (hh:history G v q q0 (p 2)(p 12)u F V k0 z0 f0 a0)(sh:derives G (shape variable f0 dom name)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 pose (frame1:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ P0).
 assert (frame0:derives G (frame (shr v q))) by (apply ArithmeticTypedSourceParallelContractum.shared_model;destruct O as [src guard last frame0 t0 c0];exact frame0).
 assert (normal:derives G (nf (at_model b)(p 2)u)).
 { eapply (ArithmeticGuardedSourceChildTyping.select child G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K _ O E P0 HF HA).
   intros J g Q aa bb ca cb m place kids;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,at_model_rename.
   pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
   pose (base:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
   pose (ns:=ArithmeticSourceBetaCommonRoom.depth _ _ _ _ _ _ base);pose (size:=and_left _ _ _ (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1)).
   assert (cost:derives J (room Q (rn g v)(rn g(p 2))(rn g u))) by (unfold room,ArithmeticGuardedCapturedNeutralNormal.room;repeat first [exact (ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ place)|exact (ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ place)|exact size|solve [eapply transitive;[exact ns|apply ArithmeticTermTowerBounds.increasing]]|apply and_intro]).
   lift m P0 p0 ArithmeticParallelPassBounds.ready_rename;lift m sh sh1 shape_ren.
   pose (fq:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ p0).
   assert (fp:derives J (frame (shr (rn g v)(ren g q)))) by (apply ArithmeticTypedSourceParallelContractum.shared_model;destruct o1 as [src guard last fp t0 c0];exact fp).
   pose (trip:=ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hh);destruct trip as [sf sa sz cap].
   eapply (ArithmeticTypedSourceTransfer.auxiliary J Q _ ArithmeticNormalizedProgram.Normal [rn g(p 2);rn g u]);[exact (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place)|].
   eapply (ArithmeticFusedHigherLeafNormal.normal J Q (shr (rn g v)(ren g q))(shr (rn g v)(ren g q0))(shr (rn g v)(ren g q0))(rn g v)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V)(rn g k0)(rn g z0)(rn g f0)(rn g a0)(rn g dom)variable(rn g name));[exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ place)|exact cost|exact fp|exact fq|near kids|exact sz|exact sh1|exact cap]. }
 destruct hh as [sf sa sz cap]. eapply (ArithmeticFusedHigherLeafNormal.terminal G v q0 (p 2)f0 F k0 dom variable name _ frame1 sh);[eapply and_left;do 3 eapply and_right;exact cap|].
 intros J g ann m ended;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren.
 pose proof (m _ normal) as nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,at_model_rename in nu.
 eapply (ArithmeticCapturedGeneratedHeads.application child J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K) o1 eq mp hf ha nu).
 intros L l kl zl fl al ml _;pose proof (ml _ ended) as shape0;change (derives L (rename_formula l (shape variable (rn g F) ann (rn g name)))) in shape0;rewrite shape_ren in shape0.
 eapply heads;exact shape0.
Qed.
Definition successor (child:ArithmeticCapturedSourceApplication.child_cases) G variable dom name l e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (pos:derives G (Eq (p 12)(Succ l)))(sel:derives G (Eq f(var Zero)))(src:derives G (shape variable (wx 7)dom name)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 assert (fn:derives G (lambda (wx 7))) by (eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact src|apply ArithmeticTypedEnvironment.lambda_intro]).
 eapply (ArithmeticFusedHigherSelectedSource.literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K l _ O E P0 HF HA pos sel fn).
 intros J g z0 f0 a0 m sf sa sz pin cap;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m src identity0 shape_ren.
 eapply (returned child J variable (rn g dom)(rn g name) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g l)z0 f0 a0 o1 eq mp hf ha);
 [constructor;[exact sf|exact sa|exact sz|rewrite <-ArithmeticCapturedApplicationOrigin.reconvert;exact cap]|exact (transitivity _ _ _ _ pin identity0)].
Qed.
Theorem application (child:ArithmeticCapturedSourceApplication.child_cases) G variable dom name e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (pos:derives G (Le one(p 12)))(sel:derives G (Eq f(var Zero)))(src:derives G (shape variable (wx 7)dom name)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedJointHistoryBudget.elapsed G one (p 12) _ pos);intros J g m l eq;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 assert (grade:derives J (Eq (rn g(p 12))(Succ l))).
 { eapply transitivity;[apply symmetry;exact eq|]. eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,ArithmeticAdditionOrder.left_zero]. }
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as em;cbn [rename_formula] in em;rewrite ArithmeticBinaryConstructors.binary_rename in em.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m src identity0 shape_ren.
 pose proof (m _ sel) as selected;cbn [rename_formula] in selected;rewrite ArithmeticArgumentPruning.unary_rename in selected.
 exact (successor child J variable (rn g dom)(rn g name)l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)o1 em mp hf ha grade selected identity0).
Qed.
End ArithmeticFusedHigherLeafRule.
Print Assumptions ArithmeticFusedHigherLeafRule.application.
