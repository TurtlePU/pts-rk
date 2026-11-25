(** Recover strict domain and nonstrict codomain budgets in both real contracting application paths. Rank depends on the selected declaration, including for arbitrary returned lambda heads. *)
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
Module ArithmeticCapturedSpineGrades.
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
Theorem operator G P s b x h y j F a p f0 a0 w t (M:derives G (conditions P))(R:derives G (row P s b x h y j))(E:derives G (Eq b(app F a)))
 (O:derives G (frame P s F a x f0 a0 p))(G0:derives G (Or (Eq f0(lam w t))(weak P (s 0) f0 w t))):derives G (bounds (p 3)(p 5)(s 8)).
Proof.
 assert (nb:derives G (nf P (Succ(s 0)) b)) by near R.
 pose proof (ArithmeticSourceBetaApplicationParts.children G P (Succ(s 0)) b F a M nb E) as kids.
 assert (go:derives G (inp P (slots (s 0)(s 1)(s 3)(s 2)(s 8)) F (pi(p 0)(p 1)) f0 w t)).
 { unfold inp,ArithmeticNeutralSpineInduction.input,slots,ArithmeticNeutralSpineOrigin.slots;cbn [nth];repeat first [get kids|exact G0|near O|apply and_intro]. }
 eapply (ArithmeticNeutralSpineOrigin.actual G P (s 0)(s 1)(s 3)(s 2)(s 7)(s 8) F (pi(p 0)(p 1)) f0 w t _ M);[near R|near R|near R|exact go|].
 intros J f Q m mq inc0 grade;rewrite ArithmeticTypedProductGrades.bounds_rename;rewrite ArithmeticBinaryConstructors.binary_rename in grade.
 pose proof (m _ (and_left _ _ _ O)) as orig;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren in orig;cbn [rename_term] in orig;rewrite ArithmeticBinaryConstructors.binary_rename in orig.
 exact (and_left _ _ _ (ArithmeticNeutralSpineGrade.application _ _ _ (rn f(s 8)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq inc0 orig grade)).
Qed.
Definition rank kind r (p:nat->term):=match kind with ArithmeticCapturedInnerReadCases.Neutral=>Eq Zero Zero|_=>bounds (p 3)(p 5) r end.
Theorem at_path G P s b x h y j F a p fr ar kind q (M:derives G (conditions P))(R:derives G (row P s b x h y j))(E:derives G (Eq b(app F a)))
 (O:derives G (frame P s F a x fr ar p))(H:derives G (result kind P (s 0) fr ar h (s 5) q)):derives G (rank kind (s 8) p).
Proof.
 destruct kind;[apply eq_reflexivity| |];eapply (operator G P s b x h y j F a p fr ar (q 2)(q 3) M R E O);[apply or_left;get H|apply or_right;get H].
Qed.
Theorem observe G P s b x h y j F a X (M:derives G (conditions P))(R:derives G (row P s b x h y j))(E:derives G (Eq b(app F a)))
 (use:forall J f kind p q fr ar,move G J f->
 derives J (row (rename_parameters f P)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j))->
 derives J (frame (rename_parameters f P)(act f s)(rn f F)(rn f a)(rn f x) fr ar p)->
 derives J (result kind (rename_parameters f P)(rn f(s 0)) fr ar (rn f h)(rn f(s 5)) q)->
 derives J (rank kind (rn f(s 8)) p)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticCapturedInnerReadCases.observe G P s b x h y j F a X M R E);intros J f kind p q fr ar m r fr0 path0;pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 exact (use J f kind p q fr ar m r fr0 path0 (at_path J (rename_parameters f P)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j)(rn f F)(rn f a) p fr ar kind q mq r e fr0 path0)).
Qed.
Theorem returned G P n D A v c r t T x h u ann body z gv (M:derives G (conditions P))(D0:derives G (ty P n D A(srt c)))(N:derives G (nf P n A))(C:derives G (raw P Natural [c;r]))
 (T0:derives G (ty P (Succ n)(xt D A) t T))(N0:derives G (nf P (Succ n) t))(F:derives G (Not (lambda t)))(S:derives G (sub P Zero v t x))
 (R:derives G (rd P n x h u))(E:derives G (Eq u(lam ann body)))(CT:derives G (ty P (Succ n)(xt D A) T(srt z)))(V:derives G (raw P Natural [z;gv])):derives G (Le gv r).
Proof.
 eapply (ArithmeticNeutralSpineTrigger.returned G P n x h u ann body _ M R E);intros J f step w y m tr.
 pose (p:=slots (rn f n)(rn f D)(rn f A)(rn f v)(rn f r)).
 pose proof (m _ M) as mp;rewrite conditions_rename in mp.
 pose proof (m _ T0) as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in ty0.
 pose proof (m _ N0) as n0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in n0;pose proof (m _ F) as no;change (derives J (Not (rf f(lambda t)))) in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no.
 pose proof (m _ S) as sr;rewrite fact_rename in sr.
 assert (go:derives J (inp (rename_parameters f P) p (rn f t)(rn f T)(rn f x) w y)).
 { unfold inp,ArithmeticNeutralSpineInduction.input,p,slots,ArithmeticNeutralSpineOrigin.slots;cbn [nth];apply and_intro;[exact ty0|apply and_intro;[exact n0|apply and_intro;[exact no|apply and_intro;[exact sr|]]]];destruct step;[apply or_right|apply or_left];exact tr. }
 pose proof (m _ D0) as dom;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in dom.
 pose proof (m _ N) as n1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in n1;pose proof (m _ C) as c0;rewrite fact_rename in c0.
 eapply (ArithmeticNeutralSpineOrigin.actual J (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f v)(rn f c)(rn f r)(rn f t)(rn f T)(rn f x) w y _ mp dom n1 c0 go).
 intros K g Q mg mq inc0 grade;rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (fg:=fun i=>g(f i));pose (mv:=join _ _ _ _ _ m mg).
 pose proof (mv _ CT) as ct;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ct.
 pose proof (mv _ V) as num;rewrite fact_rename in num;rewrite ArithmeticCapturedBetaEndpoint.model_comp in inc0;repeat rewrite ArithmeticEquality.rename_term_comp in grade.
 eapply (ArithmeticFusedReturnedDescent.grade_limit K Q (Succ(rn fg n))(xt(rn fg D)(rn fg A))(rn fg T)(rn fg z)(rn fg gv)(rn fg r) mq);
 [exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc0 ct)|exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc0 num)|get grade].
Qed.
End ArithmeticCapturedSpineGrades.
Print Assumptions ArithmeticCapturedSpineGrades.observe.
Print Assumptions ArithmeticCapturedSpineGrades.returned.
