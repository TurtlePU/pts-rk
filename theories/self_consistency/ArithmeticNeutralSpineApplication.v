(** If substitution makes an original neutral application contract, the genuine weak step triggers the proper source-operator induction hypothesis. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticNormalizedFacts ArithmeticCapturedSelectedHead ArithmeticCapturedApplicationSubstitution ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticSelectedVariableClassifier ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs.
From PTSrk.SelfConsistency Require Import ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticTypedEnvironment ArithmeticFusedZeroHead ArithmeticTypedSourceTransfer ArithmeticFusedReturnedDescent.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticGroundHornSyntax ArithmeticNeutralSpineGrade ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralSpineInduction ArithmeticCapturedApplicationSubstitution ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticJointBetaInputs ArithmeticSourceBetaApplicationParts ArithmeticTreeDeductions.
Module ArithmeticNeutralSpineApplication.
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
Definition smaller P (p:nat->term) t F T x:=And (ty P (p 0)(p 1) F T)(And (nf P (p 0) F)(And (Not (lambda F))
 (And (sub P (p 2)(p 3) F x)(Le (Succ F) t)))).
Lemma smaller_ren P p t F T x f:rf f (smaller P p t F T x)=smaller (rename_parameters f P)(act f p)(rn f t)(rn f F)(rn f T)(rn f x).
Proof. unfold smaller,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,fact_rename;reflexivity. Qed.
Definition convert G P p t T x w y F a (H:derives G (inp P p t T x w y))(E:derives G (Eq x(app F a))):derives G (weak P (p 5)(app F a) w y).
Proof.
 eapply or_elim;[get H| |].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ TLam TApp);[discriminate|eapply transitivity;[apply symmetry;apply here|apply under;exact E]].
 - eapply ArithmeticFactTransport.transport;[|apply here];split;[apply eq_reflexivity|split;[apply under;exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Qed.
Definition child G P Q p t F T x w y (A:derives G (prior P Q p t))(S:derives G (smaller P p t F T x))
 (H:derives G (Or (Eq x(lam w y))(weak P (p 5) x w y))):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof. eapply (ArithmeticNeutralSpineInduction.child G P Q p t F T x w y A);[get S|unfold inp,ArithmeticNeutralSpineInduction.input;repeat first [exact H|get S|apply and_intro]]. Qed.
Theorem weak_child G P Q p t F T x a w y (M:derives G (conditions P))(A:derives G (prior P Q p t))(S:derives G (smaller P p t F T x))
 (W:derives G (weak P (p 5)(app x a) w y)):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof.
 eapply (ArithmeticCapturedWeakApplication.project G P (p 5) x a w y _ M W).
 - intros J f U b u v m ef ew sr;rewrite ArithmeticNeutralSpineGrade.priced_ren;pose proof (m _ A) as pr;rewrite ArithmeticNeutralSpineInduction.prior_ren in pr.
   pose proof (m _ S) as sm;rewrite smaller_ren in sm.
   eapply (child J (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t)(rn f F)(rn f T)(rn f x) U b pr sm);apply or_left;exact ef.
 - intros J f h v m ew ey ws;rewrite ArithmeticNeutralSpineGrade.priced_ren;pose proof (m _ A) as pr;rewrite ArithmeticNeutralSpineInduction.prior_ren in pr.
   pose proof (m _ S) as sm;rewrite smaller_ren in sm.
   eapply (child J (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t)(rn f F)(rn f T)(rn f x) h v pr sm);apply or_right;exact ws.
Qed.
Theorem application G P Q p t T x w y F a (M:derives G (conditions P))(N:derives G (conditions Q))(I:derives G (inc P Q))(pr:derives G (prior P Q p t))
 (H:derives G (inp P p t T x w y))(E:derives G (Eq t(app F a))):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof.
 assert (tv:derives G (ty P (p 0)(p 1)(app F a) T)) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ H)];eqs).
 assert (n0:derives G (nf P (p 0) t)) by get H.
 assert (na:derives G (nf P (p 0)(app F a))) by (eapply ArithmeticFactTransport.transport;[|exact n0];eqs).
 pose proof (ArithmeticJointBetaInputs.source_not_lambda G P (p 0) F a M na) as neg.
 pose proof (ArithmeticSourceBetaApplicationParts.children G P (p 0) t F a M n0 E) as norms.
 assert (less:derives G (Le (Succ F)t)) by (eapply right_equality;[apply symmetry;exact E|apply ArithmeticBinaryConstructors.first_bound]).
 eapply (ArithmeticNormalizedApplicationOrigin.observe G P (p 0)(p 1) F a T _ M tv (and_right _ _ _ norms)).
 intros J f U B ca av cb bv q h j m source;pose proof (m _ H) as h0;rewrite ArithmeticNeutralSpineInduction.inp_ren in h0.
 pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply (ArithmeticCapturedApplicationSubstitution.project J (rename_parameters f P)(rn f(p 2))(rn f(p 3))(rn f t)(rn f F)(rn f a)(rn f x) _ mq e);[get h0|].
 intros K g fr ar mg ex sf sa;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticNeutralSpineGrade.priced_ren.
 pose (fg:=fun i=>g(f i));pose (mv:=join _ _ _ _ _ m mg).
 pose proof (mg _ source) as so;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in so.
 pose proof (mv _ M) as m2;rewrite conditions_rename in m2;pose proof (mv _ N) as n2;rewrite conditions_rename in n2;pose proof (mv _ I) as i2;rewrite ArithmeticTypedSourceTransfer.includes_rename in i2.
 pose proof (mv _ pr) as pr2;rewrite ArithmeticNeutralSpineInduction.prior_ren in pr2.
 pose proof (mv _ H) as inp2;rewrite ArithmeticNeutralSpineInduction.inp_ren in inp2;rewrite ArithmeticEquality.rename_term_comp in ex.
 pose proof (convert _ _ _ _ _ _ _ _ _ _ inp2 ex) as weak0.
 pose proof (mv _ (and_left _ _ _ norms)) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (mv _ neg) as non;change (derives K (Not (rf fg (lambda F)))) in non;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in non.
 change (derives K (sub (rename_parameters g(rename_parameters f P))(rn g(rn f(p 2)))(rn g(rn f(p 3)))(rn g(rn f F)) fr)) in sf;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in sf.
 assert (small:derives K (smaller (rename_parameters fg P)(act fg p)(rn fg t)(rn fg F)(pi (rn g U)(rn g B)) fr)).
 { unfold smaller;repeat first [get so|exact nn|exact non|exact sf|exact (mv _ less)|apply and_intro]. }
 pose proof (weak_child K (rename_parameters fg P)(rename_parameters fg Q)(act fg p)(rn fg t)(rn fg F)(pi (rn g U)(rn g B)) fr ar (rn fg w)(rn fg y) m2 pr2 small weak0) as grade.
 eapply and_right;eapply ArithmeticNeutralSpineGrade.application;[exact n2|exact i2|exact so|exact grade].
Qed.
End ArithmeticNeutralSpineApplication.
Print Assumptions ArithmeticNeutralSpineApplication.application.
