(** A genuine physical function-child sweep returning a normal lambda inherits its original product domain budget, including when the first lambda occurred before the terminal digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticNormalizedFacts ArithmeticCapturedSelectedHead ArithmeticCapturedApplicationSubstitution ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticSelectedVariableClassifier ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs.
From PTSrk.SelfConsistency Require Import ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticTypedEnvironment ArithmeticFusedZeroHead ArithmeticTypedSourceTransfer ArithmeticFusedReturnedDescent.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticGroundHornSyntax ArithmeticNeutralSpineGrade ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralSpineInduction ArithmeticCapturedApplicationSubstitution ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticJointBetaInputs ArithmeticSourceBetaApplicationParts ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralSpineDeclaration ArithmeticNeutralSpineLeaves ArithmeticNeutralSpineApplication ArithmeticNeutralSpineTrigger ArithmeticTypedHeadCases ArithmeticNeutralTraceSteps.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralSpineOrigin ArithmeticCapturedInnerReadCases ArithmeticCapturedInnerApplication ArithmeticCapturedLowerEntry ArithmeticTypedProductGrades ArithmeticFusedReturnedDescent.
From PTSrk.SelfConsistency Require Import ArithmeticProjectedBinderWeakening ArithmeticSelectedSourceHistories ArithmeticTermTowerBounds ArithmeticNeutralSpineHistoryRead ArithmeticNeutralClassifierReadback ArithmeticNeutralReadbackChildren ArithmeticSourceBinderOffsets ArithmeticCapturedIntermediate ArithmeticSourceBetaCommonRoom.
Module ArithmeticNeutralSpineHistoryGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation action:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation rf:=rename_formula.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation sub P k a b x:=(fact (syntax_table P)(Succ(syntax_bound P)) Substitute [k;a;b;x]).
Local Abbreviation weak P n t w u:=(ArithmeticNormalizedFacts.fact (normal_table P)(Succ(normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;t;w;u]).
Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation box P:=(Add (syntax_bound P)(normal_bound P)).
Local Abbreviation inp:=ArithmeticNeutralSpineInduction.input.
Local Abbreviation prior:=ArithmeticNeutralSpineInduction.prior.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticNormalizedApplicationOrigin.parts.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation basis:=ArithmeticNeutralSpineLeaves.basis.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation var:=(unary TVar).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation slots:=ArithmeticNeutralSpineOrigin.slots.
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation frame:=ArithmeticCapturedInnerApplication.frame.
Local Abbreviation result:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation path:=ArithmeticCapturedInnerReadCases.path.
Local Abbreviation grade_kind:=ArithmeticCapturedInnerReadCases.Neutral.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Abbreviation receipt Q n x t v:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n x t v).
Local Abbreviation dom:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition up G P Q n D f a C U B ca av cb bv t h j (I:derives G (inc P Q))(O:derives G (orig P n D f a C U B ca av cb bv t h j)):
 derives G (orig Q n D f a C U B ca av cb bv t h j).
Proof.
 unfold orig,ArithmeticNormalizedApplicationOrigin.parts.
 repeat first [solve [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);get O]|
 solve [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I);get O]|
 solve [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ I);get O]|
 solve [eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ I);get O]|
 solve [eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get O]|apply and_intro].
Qed.
Definition ranked G Q n D A v c r f a T U B ca av cb bv t h j F ann body raw cert (M:derives G (conditions Q))
 (D0:derives G (dom Q n D v A c r))(O:derives G (orig Q (Succ n)(xt D A) f a T U B ca av cb bv t h j))
 (NF:derives G (nf Q (Succ n) f))(NL:derives G (Not(lambda f)))(S:derives G (sub Q Zero v f raw))
 (R:derives G (rd Q n raw cert F))(E:derives G (Eq F(lam ann body))):derives G (bounds av bv r).
Proof.
 eapply (ArithmeticNeutralSpineTrigger.returned G Q n raw cert F ann body _ M R E);intros J g step w y m trig;rewrite ArithmeticTypedProductGrades.bounds_rename.
 pose proof (m _ M) as mq;rewrite conditions_rename in mq;pose proof (m _ D0) as d;rewrite ArithmeticSourceBinderOffsets.input_ren in d.
 pose proof (m _ O) as o;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename in o;cbn [rename_term] in o.
 pose proof (m _ S) as su;rewrite fact_rename in su;pose proof (m _ NF) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (m _ NL) as non;change (derives J (Not (rf g(lambda f)))) in non;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in non.
 pose (p:=slots (rn g n)(rn g D)(rn g A)(rn g v)(rn g r)).
 assert (go:derives J (inp (rename_parameters g Q) p (rn g f)(pi(rn g U)(rn g B))(rn g raw) w y)).
 { unfold inp,ArithmeticNeutralSpineInduction.input,p,slots,ArithmeticNeutralSpineOrigin.slots;cbn [nth];apply and_intro;[get o|apply and_intro;[exact nn|apply and_intro;[exact non|apply and_intro;[exact su|]]]];destruct step;[apply or_right|apply or_left];exact trig. }
 eapply (ArithmeticNeutralSpineOrigin.actual J (rename_parameters g Q)(rn g n)(rn g D)(rn g A)(rn g v)(rn g c)(rn g r)(rn g f)(pi(rn g U)(rn g B))(rn g raw) w y _ mq);[near d|near d|near d|exact go|].
 intros K l Z ml mz iz grade;rewrite ArithmeticTypedProductGrades.bounds_rename;rewrite ArithmeticBinaryConstructors.binary_rename in grade.
 pose proof (ml _ o) as oo;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename in oo;cbn [rename_term] in oo.
 exact (and_left _ _ _ (ArithmeticNeutralSpineGrade.application _ _ _ (rn l(rn g r)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ mz iz oo grade)).
Qed.
Theorem physical G P Q z q n D A v c r f a T U B ca av cb bv t h j F L ann body (M:derives G (conditions P))(Q0:derives G (conditions Q))
 (inc0:derives G (inc P Q))(d:derives G (dom P n D v A c r))(o:derives G (orig P (Succ n)(xt D A) f a T U B ca av cb bv t h j))
 (n0:derives G (nf P (Succ n)(app f a)))(ne:derives G (nf Q n F))(eq:derives G (Eq F(lam ann body)))
 (oh:derives G (seen z q n A f v r F L))(rq:derives G (ready z q))(sp:derives G (Le (syntax_bound P) z))(np:derives G (Le (normal_bound P) z))(nl:derives G (Le n z))
 (sr:derives G (Le (it 1100 z)(syntax_bound Q)))(nr:derives G (Le (it 1100 z)(normal_bound Q))):derives G (bounds av bv r).
Proof.
 pose proof (and_left _ _ _ (ArithmeticSourceBetaApplicationParts.children _ P (Succ n)(app f a) f a M n0 (eq_reflexivity _ _))) as fn.
 pose proof (ArithmeticJointBetaInputs.source_not_lambda _ P (Succ n) f a M n0) as no.
 assert (nv:derives G (nf P n v)) by near d.
 pose proof (ArithmeticNeutralSpineHistoryRead.history G P Q z q n A f v r F L M Q0 rq fn nv ne oh sp np nl sr nr) as receipt0.
 assert (d0:derives G (dom Q n D v A c r)).
 { unfold dom,ArithmeticSourceBinderOffsets.input,ArithmeticProjectedBinderWeakening.typed;repeat first
   [solve [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc0);near d]|solve [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc0);near d]|solve [eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc0);near d]|apply and_intro]. }
 pose proof (up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inc0 o) as o0;pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc0 fn) as nq.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact receipt0|];intros J g raw cert m sub rd0;rewrite ArithmeticTypedProductGrades.bounds_rename.
 pose proof (m _ Q0) as mq;rewrite conditions_rename in mq;pose proof (m _ d0) as dd;rewrite ArithmeticSourceBinderOffsets.input_ren in dd.
 pose proof (m _ o0) as oo;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename in oo;cbn [rename_term] in oo.
 change (derives G (nf Q (Succ n) f)) in nq;pose proof (m _ nq) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (m _ no) as neg;change (derives J (Not (rf g(lambda f)))) in neg;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in neg;pose proof (m _ eq) as e;cbn [rf rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply (ranked J (rename_parameters g Q)(rn g n)(rn g D)(rn g A)(rn g v)(rn g c)(rn g r)(rn g f)(rn g a)(rn g T)(rn g U)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g t)(rn g h)(rn g j)(rn g F)(rn g ann)(rn g body) raw cert mq dd oo nn neg);[exact sub|exact rd0|exact e].
Qed.
End ArithmeticNeutralSpineHistoryGrade.
Print Assumptions ArithmeticNeutralSpineHistoryGrade.physical.
