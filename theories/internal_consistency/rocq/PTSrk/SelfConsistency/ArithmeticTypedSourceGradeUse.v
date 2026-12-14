(** Introduction and elimination at a graded source window, using the same
    bounded fields and intervals as the ordinary source tree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticSourcePacketAccess ArithmeticSourceJudgmentFields ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceCanonicalUse ArithmeticTypedSourceCanonicalSyntax ArithmeticTermTowerBounds ArithmeticSourceStageConstruction ArithmeticSourceStructuralRules ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses ArithmeticSourceBottomModels.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeCases ArithmeticSourceCommonImages ArithmeticSourceEqualityPackets ArithmeticSourceLocations ArithmeticSourceStageUse ArithmeticSourceStageSelection ArithmeticTypedSourceGradeOrigins ArithmeticTypedSourceImageContext.
Module ArithmeticTypedSourceGradeUse.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation output:=ArithmeticSourcePacketWindow.output.
Local Abbreviation claim:=ArithmeticSourcePacketAccess.claim.
Local Abbreviation cap e c:= (Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0)).

Local Abbreviation covered:=ArithmeticTypedSourceGradeWindow.covered.
Local Abbreviation template:=ArithmeticTypedSourceGradeWindow.template.
Local Abbreviation prefix:=ArithmeticSourcePacketAccess.prefix.
Local Abbreviation fields:=ArithmeticSourcePacketAccess.bound_fields.
Local Abbreviation stage:=ArithmeticSourcePacketWindow.stage.
Definition solves G (b:bool) e c z C (t u:term) A:=forall J (f:nat->nat) (a:nat->term),
 ArithmeticSourceModelWitnesses.extends G J f->fields J (acted f e) a->
 derives J (Le (Add (a 0) (rename_term f c)) (a 1))->derives J (stage (acted f e) a)->
 derives J (prefix (acted f e) a (rename_term f z) (rename_term f C))->
 derives J (grade (output a) (a 14) (a 15) (rename_term f A) (rename_term f c)).
Definition change G P n D A B K (E:derives G (Eq A B)) (H:derives G (grade P n D A K)):derives G (grade P n D B K).
Proof. pose proof (eq_subst G A B (grade (rename_parameters S P) (shift_term n) (shift_term D) (Var 0) (shift_term K))) as Z.
 unfold inst in Z;rewrite !ArithmeticTypedSourceGradeCertificate.grade_subst,!parameters_inst,!instantiate_shift_term in Z;exact (Z E H). Defined.
Definition answer G b o e a z C t u A K
 (PX:derives G (prefix e a (a 16) (a 17)))
 (E:derives G (Eq (claim o (a 16) (a 17) (a 18) (a 19) (a 20)) (claim b z C t u A)))
 (F:derives G (prefix e a z C)->derives G (grade (output a) (a 14) (a 15) A K)):
 derives G (grade (output a) (a 14) (a 15) (a 20) K).
Proof. destruct o,b.
 - destruct (ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ E) as [HZ [HC [_ [_ HA]]]].
   eapply change;[apply symmetry;exact HA|apply F;eapply ArithmeticSourceJudgmentFields.prefix_equal;[exact HZ|exact HC|exact PX]].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact E].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|exact E].
 - destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ E) as [HZ [HC [_ HA]]].
   eapply change;[apply symmetry;exact HA|apply F;eapply ArithmeticSourceJudgmentFields.prefix_equal;[exact HZ|exact HC|exact PX]].
Defined.
Definition close G b e c z C t u A (F:solves G b e c z C t u A):derives G (covered e c (claim b z C t u A)).
Proof. unfold ArithmeticTypedSourceGradeWindow.covered;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold ArithmeticTypedSourceGradeWindow.inspect;apply imp_intro,imp_intro,and_intro;apply imp_intro.
 all:let f:=constr:(fun i=>21+i) in let ev:=constr:(acted f e) in
 lazymatch goal with |-derives (?X::_) _=>
 lazymatch X with Eq ?q _=>let o:=lazymatch q with ArithmeticSourcePacketAccess.claim ?mode _ _ _ _ _=>mode|_=>fail "unknown" q end in
 eapply (answer _ b o ev Var (up 21 z) (up 21 C) (up 21 t) (up 21 u) (up 21 A) (up 21 c)) end end.
 all:try (apply under;eapply and_right;apply here).
 all:try (unfold up;rewrite <-ArithmeticSourcePacketAccess.claim_rename;apply here).
 all:intro PX0;apply (F _ (fun i=>21+i) Var);[intros B0 HB;do 3 apply under;apply push;exact HB|intros i K;do 3 apply under;apply ArithmeticClauseAssignments.variable_bound;exact K|do 2 apply under;apply here|apply under;eapply and_left;apply here|exact PX0].
Defined.
Definition context_case G e c z C:derives G (covered e c (cj z C)).
Proof.
 unfold ArithmeticTypedSourceGradeWindow.covered;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold ArithmeticTypedSourceGradeWindow.inspect;apply imp_intro,imp_intro,and_intro;apply imp_intro,false_elim.
 all:unfold up,cj;rewrite ArithmeticArgumentPruning.unary_rename;unfold acted.
 - eapply (ArithmeticTreeDeductions.unary_distinct _ CVar GEmpty);[discriminate|apply here].
 - eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl GEmpty);[discriminate|apply here].
Defined.
Definition selected G b e a c z C t u A (H:derives G (covered e c (claim b z C t u A)))
 (SRC:derives G (Le (claim b z C t u A) (e 0))) (FB:fields G e a) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (SG:derives G (stage e a)) (PR:derives G (prefix e a z C)):derives G (grade (output a) (a 14) (a 15) A c).
Proof. pose proof (ArithmeticSourceJudgmentFields.chosen _ b e a z C t u A FB SG SRC) as B.
 destruct b;[eapply (ArithmeticTypedSourceGradeWindow.extract _ true e a c z C t u A)|eapply (ArithmeticTypedSourceGradeWindow.extract _ false e a c z C t t A)];eassumption.
Defined.
Definition old_child G e d j (C:derives G (cap e d)) (H:derives G (child template e d j)):derives G (child ArithmeticSourcePacketWindow.template e d j).
Proof.
 pose proof (renaming _ _ S C) as PC;cbn [rename_formula] in PC;rewrite ArithmeticTermTowerBounds.iterate_rename in PC.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite child_rename.
 eapply (install _ _ _ _ (Var 0));[eapply and_left;eapply and_right;apply here|eapply and_left;do 2 eapply and_right;apply here|].
 eapply ArithmeticTypedSourceGradeWindow.recover;[eapply ArithmeticTypedSourceGradeWindow.smaller;[eapply and_left;apply here|apply under;exact PC]|do 3 eapply and_right;apply here].
Defined.
Definition part G e d j (C:derives G (cap e d)) (H:derives G (result template e d j)):derives G (covered e d j).
Proof. rewrite ArithmeticTypedSourceGradeWindow.exact_template in H;eapply and_right;exact (imp_elim _ _ _ H C). Defined.
Definition request G b e a d z C t u A (C0:derives G (cap e d)) (X:derives G (child template e d (claim b z C t u A)))
 (FB:fields G e a) (SL:derives G (Le (Add (a 0) d) (a 1))) (SG:derives G (stage e a)) (PR:derives G (prefix e a z C)):
 derives G (grade (output a) (a 14) (a 15) A d).
Proof.
 pose proof (renaming _ _ S C0) as PC;cbn [rename_formula] in PC;rewrite ArithmeticTermTowerBounds.iterate_rename in PC.
 pose proof (renaming _ _ S SL) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ S SG) as PS;rewrite ArithmeticSourcePacketWindow.stage_rename in PS.
 pose proof (renaming _ _ S PR) as PP;rewrite ArithmeticSourcePacketAccess.prefix_rename in PP.
 eapply ex_elim;[exact X|];unfold shift_formula;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename,ArithmeticSourcePacketWindow.output_rename.
 match goal with |-derives (?F::?CX) _=>pose proof (here CX F) as F0 end.
 pose proof (and_left _ _ _ F0) as YD;pose proof (and_right _ _ _ (and_right _ _ _ F0)) as F1;pose proof (and_left _ _ _ F1) as TREE;pose proof (and_right _ _ _ F1) as IH.
 pose proof (part _ _ _ _ (ArithmeticTypedSourceGradeWindow.smaller _ (acted S e) _ _ YD (under _ _ _ PC)) IH) as GRADE.
 eapply ArithmeticTypedSourceGradeCertificate.transfer;[apply ArithmeticTypedSourceCanonicalUse.same;apply ArithmeticSourceStructuralRules.destination with (e:=acted S e);apply under;exact PS|exact YD|].
 eapply (selected _ b (acted S e) (acted S a) (Var 0) (shift_term z) (shift_term C) (shift_term t) (shift_term u) (shift_term A)).
 - unfold shift_term;rewrite <-ArithmeticSourcePacketAccess.claim_rename;exact GRADE.
 - unfold shift_term;rewrite <-ArithmeticSourcePacketAccess.claim_rename;apply reflects;exact (field_bound _ _ _ Tree [Var 0;shift_term (claim b z C t u A)] 1 TREE).
 - intros i I;apply under;exact (renaming _ _ S (FB i I)).
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact YD|apply under;exact PD].
 - apply under;exact PS.
 - apply under;exact PP.
Defined.
Definition inherit G b b' e c d z C t u v w A (D0:derives G (Le d c)) (C0:derives G (cap e c))
 (X:derives G (child template e d (claim b' z C v w A))):derives G (covered e c (claim b z C t u A)).
Proof.
 apply close;intros J f a m L SL SG PR.
 pose proof (m _ C0) as PC;cbn [rename_formula] in PC;rewrite ArithmeticTermTowerBounds.iterate_rename in PC.
 pose proof (m _ X) as XX;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in XX.
 eapply ArithmeticTypedSourceGradeCertificate.transfer;[apply ArithmeticTypedSourceCanonicalUse.same;eapply ArithmeticSourceStructuralRules.destination;exact SG|exact (m _ D0)|].
 eapply (request _ b' (acted f e) a);[eapply ArithmeticTypedSourceGradeWindow.smaller;[exact (m _ D0)|exact PC]|exact XX|exact L|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact (m _ D0)|exact SL]|exact SG|exact PR].
Defined.
End ArithmeticTypedSourceGradeUse.
Print Assumptions ArithmeticTypedSourceGradeUse.request.
Print Assumptions ArithmeticTypedSourceGradeUse.inherit.
