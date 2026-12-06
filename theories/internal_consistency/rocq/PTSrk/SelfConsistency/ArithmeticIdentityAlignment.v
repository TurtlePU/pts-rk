(** Complete bounded cutoff induction constructs alignment of actual
    identities of lengths n and Succ n at every k <= n. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticIdentityAlignmentSyntax ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticEnvironmentMapSeed ArithmeticEnvironmentAlignmentLift ArithmeticIdentityAlignmentValues.
Module ArithmeticIdentityAlignment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticIdentityAlignmentSyntax.ArithmeticIdentityAlignmentSyntax ArithmeticIdentityAlignmentValues.ArithmeticIdentityAlignmentValues.
Definition empty_rejects_positive G P k n E F (HK:derives G (Le (Succ k) n)) :
 branch identity_empty G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
 (query Identity [n;E]) (aligned P (Succ k) (Succ k) E F).
Proof.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>pose proof (argument C identity_empty (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
  (slot Identity) [Zero;atom GEmpty] [n;E] 0 eq_refl (here _ _)) as HN end.
 cbn [nth local_count] in HN;unfold up in HN;rewrite term_identity in HN.
 eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply forward;[apply arithmetic,order_zero|];eapply right_equality;[apply symmetry;exact HN|apply under;exact HK].
Defined.
Definition successor_node G P k n E F (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HP:derives G (at_code P k)) (HK:derives G (Le (Succ k) n)) (BE:derives G (Le E (worker_bound P)))
 (HF:derives G (identity P (Succ n) F)) :
 branch identity_extension G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
 (query Identity [n;E]) (aligned P (Succ k) (Succ k) E F).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 3 (worker_bound P) G _ BN) as PBN;unfold raise in PBN;rewrite zero_guard_rename in PBN.
 pose proof (push 3 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 pose proof (push 3 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 3 (worker_bound P) G _ BE) as PBE;unfold raise in PBE;cbn [rename_formula] in PBE.
 pose proof (push 3 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite identity_rename in PHF.
 unfold branch,raise;rewrite aligned_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C identity_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Identity)
   [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;E] 0 eq_refl (here _ _)) as HN;
  pose proof (argument C identity_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Identity)
   [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;E] 1 eq_refl (here _ _)) as HE;
  pose proof (recursive_premise C identity_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
   (query Identity [n;E]) 0 (slot Identity) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HI;
  pose proof (recursive_premise C identity_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
   (query Identity [n;E]) 1 (slot EnvShift) [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
 cbn [nth] in HN,HE.
 eapply transport;[|eapply (successor_value _ (up_parameters 3 P) (up 3 k) (Var 0) (Var 1) (Var 2));
  [apply under;exact PHM|apply under;exact PBN| | |apply under;exact PHP|exact HI|exact HS|]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]]].
 - apply reflects;eapply right_equality;[apply symmetry;exact HN|apply under;exact PHK].
 - eapply left_equality;[apply symmetry;exact HE|apply under;exact PBE].
 - eapply transport;[|apply under;exact PHF];split;[apply successor,symmetry;exact HN|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition point_successor G P k n E F (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HP:derives G (at_code P k)) (HK:derives G (Le (Succ k) n))
 (HE:derives G (identity P n E)) (HF:derives G (identity P (Succ n) F)) : derives G (aligned P (Succ k) (Succ k) E F).
Proof.
 eapply (ArithmeticHereditaryFacts.cases G Identity);[|exact (worker_model G P (core G P HM))|exact HE].
 split;[exact (empty_rejects_positive G P k n E F HK)|split;[exact (successor_node G P k n E F HM BN HP HK (identity_field G P n E 1 HE) HF)|exact tt]].
Defined.
Definition at_zero G P (HM:derives G (conditions P)) : derives G (at_code P Zero).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply (base_value _ (up_parameters 3 P));[relax PM|apply under,here|apply here].
Defined.
Definition at_successor G P k (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HP:derives G (at_code P k)) : derives G (at_code P (Succ k)).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (worker_bound P) G _ BN) as PN;unfold raise in PN;rewrite zero_guard_rename in PN.
 pose proof (push 3 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply (point_successor _ (up_parameters 3 P));[relax PM|relax PN|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_alignments G P (HM:derives G (conditions P)) (BN:derives G (zero_guard P)) : derives G (All (property P)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;exact (at_zero G P HM)|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S BN) as PN;rewrite zero_guard_rename in PN.
 apply all_intro,imp_intro;rewrite property_next.
 eapply at_successor;[apply under;exact PM|apply under;exact PN|apply here].
Defined.
Definition identities G P k n E F (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HK:derives G (Le k n)) (HE:derives G (identity P n E)) (HF:derives G (identity P (Succ n) F)) : derives G (aligned P k k E F).
Proof. pose proof (all_elim G _ k (all_alignments G P HM BN)) as HP;rewrite property_inst in HP;exact (use_at G P k n E F HP HK HE HF). Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (let P:=EnvironmentMapParameters (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in Imp (conditions P) (Imp (zero_guard P) (All (property P)))))))))))).
Proof. do 8 apply all_intro;do 2 apply imp_intro;eapply all_alignments;[apply under,here|apply here]. Defined.
End ArithmeticIdentityAlignment.
Print Assumptions ArithmeticIdentityAlignment.identities.
Print Assumptions ArithmeticIdentityAlignment.universal.
