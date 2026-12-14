(** A generated lambda or any available weak step of a substituted neutral forces a bounded original classifier, independently of the length of its application spine. *)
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
Module ArithmeticNeutralSpineOrigin.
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
Lemma basis_ext G P Q p q (e:forall i,p i=q i):basis G P Q p=basis G P Q q.
Proof. unfold basis,ArithmeticNeutralSpineLeaves.basis;rewrite (e 0),(e 1),(e 2),(e 4);reflexivity. Qed.
Definition raise G P Q p J f (m:move G J f)(B:basis G P Q p):basis J (rename_parameters f P)(rename_parameters f Q)(act f p).
Proof.
 intros K g name T mg num t;pose (fg:=fun i=>g(f i));pose (mv:=join _ _ _ _ _ m mg).
 change (derives K (raw (rename_parameters g(rename_parameters f P)) Natural [name;rn g(rn f(p 2))])) in num.
 change (derives K (ty (rename_parameters g(rename_parameters f P))(rn g(rn f(p 0)))(rn g(rn f(p 1)))(var name) T)) in t.
 change (derives K (priced (rename_parameters g(rename_parameters f Q))(rn g(rn f(p 4)))(rn g(rn f(p 0)))(rn g(rn f(p 1))) T)).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in num,t|-*;repeat rewrite ArithmeticEquality.rename_term_comp in t;repeat rewrite ArithmeticEquality.rename_term_comp;exact (B K fg name T mv num t).
Qed.
Definition local G P Q p t T x w y (M:derives G (conditions P))(N:derives G (conditions Q))(I:derives G (inc P Q))(B:basis G P Q p)
 (pr:derives G (prior P Q p t))(H:derives G (inp P p t T x w y)):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof.
 eapply (ArithmeticTypedHeadCases.cases G P (p 0)(p 1) t T _ M (and_left _ _ _ H)).
 - intros J f v c m e;rewrite ArithmeticNeutralSpineGrade.priced_ren;pose proof (m _ M) as mp;rewrite conditions_rename in mp;pose proof (m _ H) as h;rewrite ArithmeticNeutralSpineInduction.inp_ren in h.
   exact (ArithmeticNeutralSpineLeaves.leaf J (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y) v c mp (raise _ _ _ _ _ _ m B) h e).
 - intros J f k C V m e;rewrite ArithmeticNeutralSpineGrade.priced_ren;pose proof (m _ M) as mp;rewrite conditions_rename in mp;pose proof (m _ H) as h;rewrite ArithmeticNeutralSpineInduction.inp_ren in h.
   destruct k.
   + exact (ArithmeticNeutralSpineLeaves.product J (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y) C V mp h e).
   + apply false_elim;eapply imp_elim;[get h|apply (ArithmeticNeutralTraceSteps.lambda_equal _ C V),symmetry;exact e].
   + pose proof (m _ pr) as p0;rewrite ArithmeticNeutralSpineInduction.prior_ren in p0;pose proof (m _ N) as mq;rewrite conditions_rename in mq;pose proof (m _ I) as i;rewrite ArithmeticTypedSourceTransfer.includes_rename in i.
     exact (ArithmeticNeutralSpineApplication.application J (rename_parameters f P)(rename_parameters f Q)(act f p)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y) C V mp mq i p0 h e).
Qed.
Definition induction G P Q p (M:derives G (conditions P))(N:derives G (conditions Q))(I:derives G (inc P Q))(B:basis G P Q p):ArithmeticNeutralSpineInduction.step G P Q p.
Proof.
 intros J f P1 Q1 p1 t T x w y m ep eq pe pr h;subst P1 Q1;pose proof (m _ M) as mp;rewrite conditions_rename in mp;pose proof (m _ N) as mq;rewrite conditions_rename in mq;pose proof (m _ I) as i;rewrite ArithmeticTypedSourceTransfer.includes_rename in i.
 eapply (local J (rename_parameters f P)(rename_parameters f Q) p1 t T x w y mp mq i);[|exact pr|exact h].
 rewrite (basis_ext J _ _ p1 (act f p) pe);exact (raise _ _ _ _ _ _ m B).
Qed.
Definition slots n D A v r (i:nat):=nth i [Succ n;xt D A;Zero;v;r;n] Zero.
Definition observed G P n D A (v:term) r (t:term) T (x w y:term) X:=forall J f Q,move G J f->derives J (conditions Q)->derives J (inc (rename_parameters f P) Q)->
 derives J (priced Q (rn f r)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f T))->derives J (rename_formula f X).
Theorem actual G P n D A v c r t T x w y X (M:derives G (conditions P))(D0:derives G (ty P n D A(srt c)))(N:derives G (nf P n A))(C:derives G (raw P Natural [c;r]))
 (H:derives G (inp P (slots n D A v r) t T x w y))(use:observed G P n D A v r t T x w y X):derives G X.
Proof.
 eapply (ArithmeticNeutralSpineDeclaration.supply G P n D A c r X M D0 N C);intros J f Q m mq inc0 base.
 pose (p:=act f(slots n D A v r));pose proof (m _ M) as mp;rewrite conditions_rename in mp;pose proof (m _ H) as h;rewrite ArithmeticNeutralSpineInduction.inp_ren in h.
 assert (b:basis J (rename_parameters f P) Q p).
 { intros K g name U mg num ty0;cbn [p act ArithmeticSuperdevelopmentSubstitutionInduction.ren slots nth] in num,ty0|-*.
   repeat rewrite ArithmeticBinaryConstructors.binary_rename in ty0;repeat rewrite ArithmeticBinaryConstructors.binary_rename;cbn [rn rename_term] in num.
   exact (base K g name U mg num ty0). }
 pose proof (ArithmeticNeutralSpineInduction.run J (rename_parameters f P) Q p (induction _ _ _ _ mp mq inc0 b) (rn f t)(rn f T)(rn f x)(rn f w)(rn f y) h) as result.
 cbn [p act ArithmeticSuperdevelopmentSubstitutionInduction.ren slots nth] in result;repeat rewrite ArithmeticBinaryConstructors.binary_rename in result.
 exact (use J f Q m mq inc0 result).
Qed.
End ArithmeticNeutralSpineOrigin.
Print Assumptions ArithmeticNeutralSpineOrigin.actual.
