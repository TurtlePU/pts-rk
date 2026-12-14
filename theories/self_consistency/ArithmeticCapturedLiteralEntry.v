(** The two readbacks and the typed inputs to a generated dependent beta call,
    obtained from the selected contraction of a literal source application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticNeutralScopeInputs ArithmeticNeutralDependentSquare ArithmeticNeutralRawResult ArithmeticNeutralCompletedSquare ArithmeticNeutralLiteralProduct
 ArithmeticNeutralReadbackChildren ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticNeutralCommonSubstitutions ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback
 ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticNormalizedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticTypedSourceImages
 ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticProductResidualHistories
 ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticFormulaActions.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedLowerEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticScopedApplicationCases ArithmeticApplicationResidualCases ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticSourceStageSelection ArithmeticNormalizedProgram ArithmeticParallelPassViewSyntax ArithmeticNeutralLiteralEndpoint.
Module ArithmeticCapturedLiteralEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw P op vals:=(fact (syntax_table P)(Succ(syntax_bound P)) op vals).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation wt0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation tcost:=ArithmeticNeutralTraceReadback.budget.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].

Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation lam:=(binary TLam).
Definition slots n D a A B u z ca av cb bv i:=nth i [n;D;a;A;B;u;z;ca;av;cb;bv] Zero.
Theorem at_digit G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))(Nu:derives G (nf Q (p 2) u))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (go:forall J g body,move G J g->derives J (Eq (rn g F)(lam (rn g aa) body))->
 derives J (ArithmeticCapturedLowerEntry.bounded_rows (rename_parameters g Q)(rn g v)(act g (slots (p 2)(p 3) V aa bb u z ca av cb bv)) body)->derives J (rename_formula g X)):derives G X.
Proof.
 destruct Place as [MQ fromI toI sq nq bs bn witness storage].
 pose proof (ArithmeticNeutralLiteralEndpoint.classifier_at G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 V K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod O E P0 HA origin Raw Frm Price Sc UP Branches MQ (and_intro _ _ _ sq nq) ltac:(near C) ltac:(near C) ltac:(near C)) as classifier.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as rm;destruct rm as [MP dest incl ps pn rs nr depth ctx].
 destruct O as [[trip og bg rr da cod body0 operand] guard last frame0 term_t type_t].
 pose (s0:=fun ii=>nth ii [p 2;p 3;F;V;u;aa;bb;k0;z0;f0;a0] Zero).
 pose (s1:=slots (p 2)(p 3) V aa bb u z ca av cb bv).
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ (and_right _ _ _ HF)) as fw.
 pose proof (ArithmeticGreedyLocalPrice.endpoint _ _ _ (and_left _ _ _ fw)) as Fsmall.
 assert (all0:derives G (ArithmeticCapturedBetaEndpoint.inputs Q v q q0 s0)).
 { unfold ArithmeticCapturedBetaEndpoint.inputs,s0;cbn [nth];repeat first [exact MQ|exact frame0|exact P0|near C|exact Nu|exact depth|exact Fsmall|get Cap|
     solve [eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 3363 3413);lia|first [exact sq|exact nq]]]|apply and_intro]. }
 pose proof (ArithmeticTypedSourceTransfer.numeric G (at_model w) Q Natural [ca;av] fromI ltac:(get origin)) as va.
 pose proof (ArithmeticTypedSourceTransfer.numeric G (at_model w) Q Natural [cb;bv] fromI ltac:(get origin)) as vb.
 eapply (ArithmeticCapturedBetaEndpoint.beta G Q v q q0 s0);[exact all0|get Cap|exact S|exact T|exact U|].
 intros J g ann body m observed;unfold ArithmeticCapturedBetaEndpoint.answer,s0,act in observed;cbn [nth] in observed.
 pose proof (and_left _ _ _ observed) as funshape;pose proof (and_left _ _ _ (and_right _ _ _ observed)) as annshape.
 eapply (go J g body m).
 - eapply transitivity;[exact funshape|apply ArithmeticBinaryConstructors.binary_equal;[exact annshape|apply eq_reflexivity]].
 - pose proof (m _ C) as c0;unfold ArithmeticNeutralLiteralEndpoint.smaller in c0;cbn [rename_formula] in c0;rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in c0.
   pose proof (m _ Nu) as nu0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu0.
   pose proof (m _ witness) as lim;cbn [rename_formula rename_term] in lim;rewrite ArithmeticTermTowerBounds.iterate_rename in lim.
   eapply ArithmeticCapturedLowerEntry.paired;[exact lim| |get observed|pose proof (m _ classifier) as sq0;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in sq0;exact sq0].
   unfold slots,act;cbn [nth];pose proof (m _ va) as av0;rewrite fact_rename in av0;pose proof (m _ vb) as bv0;rewrite fact_rename in bv0.
   repeat first [near c0|get observed|exact nu0|exact av0|exact bv0|apply and_intro].
Qed.
End ArithmeticCapturedLiteralEntry.
Print Assumptions ArithmeticCapturedLiteralEntry.at_digit.
