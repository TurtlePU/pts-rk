(** Construct the paired list at the actual zero-rank redex. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedNestedSetup ArithmeticFusedIndexedNestedRelation ArithmeticNumericConstructors ArithmeticHereditaryNaturalitySetup ArithmeticRawInterchangeSetup ArithmeticRawInterchangeOperations StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.
Module ArithmeticFusedIndexedNestedSeed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module Rel:=ArithmeticFusedIndexedNestedRelation.ArithmeticFusedIndexedNestedRelation.
Definition related P E F:=A.related P Zero (A.seed P) E F.
Lemma related_ren P E F f:rename_formula f (related P E F)=related (A.rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold related;rewrite A.rel_ren;reflexivity. Qed.
Lemma related_sub P E F f:subst_formula f (related P E F)=related (A.subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold related;rewrite A.rel_sub;reflexivity. Qed.
Definition empty G P j (m:derives G (A.conditions P)) (bj:derives G (Le j (A.width P)))
 (be:derives G (Le (atom GEmpty) (A.width P))):
 derives G (A.related P j (A.seed P) (atom GEmpty) (atom GEmpty)).
Proof. eapply Rel.empty;[eapply and_left;eapply and_right;exact m|eapply A.head_bound;[exact bj|do 2 eapply and_right;exact m|exact be|exact be]]. Defined.
Definition extension G P j E F a b (m:derives G (A.conditions P)) (bj:derives G (Le j (A.width P)))
 (be:derives G (Le (binary GExtend E a) (A.width P))) (bf:derives G (Le (binary GExtend F b) (A.width P)))
 (tail:derives G (A.related P j (A.seed P) E F)) (h:derives G (shifted (A.core P) j a b)):
 derives G (A.related P j (A.seed P) (binary GExtend E a) (binary GExtend F b)).
Proof. eapply Rel.regular;[eapply and_left;eapply and_right;exact m|exact tail|exact h|eapply A.head_bound;[exact bj|do 2 eapply and_right;exact m|exact be|exact bf]]. Defined.
Definition point P E F:=Imp (envshift (A.core P) E F) (related P E F).
Definition at_code P E:=alls 1 (worker_bound (A.core P)) (point (A.up_parameters 1 P) (up 1 E) (Var 0)).
Definition property P:=at_code (A.rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E F : bounded (point P E F).
Proof. apply bounded_imp;apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E F f : rename_formula f (point P E F)=point (A.rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite envshift_rename,related_ren;reflexivity. Qed.
Lemma point_subst P E F s : subst_formula s (point P E F)=point (A.subst_parameters s P) (subst_term s E) (subst_term s F).
Proof. unfold point;cbn [subst_formula];rewrite envshift_subst,related_sub;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (A.rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,A.up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E s : subst_formula s (at_code P E)=at_code (A.subst_parameters s P) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,A.up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,A.parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (A.rename_parameters f P).
Proof. unfold property;rewrite at_rename,A.parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (A.rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E a (HP:derives G (before (property P) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P E F (HP:derives G (at_code P E)) (HF:derives G (envshift (A.core P) E F)) : derives G (related P E F).
Proof.
 pose proof (assigned 1 G (worker_bound (A.core P)) _ (fun _=>F) (fun z _=>env_field G (A.core P) E F 1 HF) HP) as H.
 rewrite point_subst,A.parameters_assign,assign_up in H;exact (imp_elim _ _ _ H HF).
Defined.
Definition empty_step G P E F (HM:derives G (A.conditions P)) (HF:derives G (envshift (A.core P) E F)) :
 branch shift_empty G (worker_bound (A.core P)) (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P)))
  (query EnvShift [E;F]) (related P E F).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>
  pose proof (argument C shift_empty (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (slot EnvShift)
   [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C shift_empty (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (slot EnvShift)
   [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HO end.
 cbn [nth local_count] in HE,HO;unfold up in HE,HO;rewrite term_identity in HE,HO.
 eapply transport;[|eapply (empty _ P Zero);[apply under;exact HM|apply zero|]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[exact HO|exact tt]]]].
 - eapply left_equality;[apply symmetry;exact HE|apply under;exact (env_field G (A.core P) E F 0 HF)].
Defined.
Definition extension_step G P E F (HM:derives G (A.conditions P))
 (HP:derives G (before (property P) E)) (HF:derives G (envshift (A.core P) E F)) :
 branch shift_extension G (worker_bound (A.core P)) (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P)))
  (query EnvShift [E;F]) (related P E F).
Proof.
 pose proof (push 4 (worker_bound (A.core P)) G _ HM) as PM;unfold raise in PM;rewrite A.cond_ren in PM.
 pose proof (push 4 (worker_bound (A.core P)) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (worker_bound (A.core P)) G _ HF) as PF;unfold raise in PF;rewrite envshift_rename in PF.
 unfold branch,raise;rewrite related_ren;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C shift_extension (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (slot EnvShift)
   [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C shift_extension (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (slot EnvShift)
   [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HO;
  pose proof (recursive_premise C shift_extension (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (query EnvShift [E;F])
   0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
  pose proof (external_premise C shift_extension (syntax_table (A.core P)) (Succ (syntax_bound (A.core P))) (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (query EnvShift [E;F])
   0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
 cbn [nth] in HE,HO.
 eapply transport;[|eapply (extension _ (A.up_parameters 4 P) Zero);[apply under;exact PM|apply zero| | | |]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[exact HO|exact tt]]]].
 - eapply left_equality;[apply symmetry;exact HE|eapply (env_field _ (A.core (A.up_parameters 4 P)) _ _ 0);apply under;exact PF].
 - eapply left_equality;[apply symmetry;exact HO|eapply (env_field _ (A.core (A.up_parameters 4 P)) _ _ 1);apply under;exact PF].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]|exact HX].
 - eapply export;[apply under;eapply and_left;exact PM|exact HS].
Defined.
Definition point_step G P E F (HM:derives G (A.conditions P))
 (HP:derives G (before (property P) E)) (HF:derives G (envshift (A.core P) E F)) : derives G (related P E F).
Proof. eapply (ArithmeticHereditaryFacts.cases G EnvShift);[|exact (worker_model G (A.core P) (and_left _ _ _ HM))|exact HF].
 split;[exact (empty_step G P E F HM HF)|split;[exact (extension_step G P E F HM HP HF)|exact tt]]. Defined.
Definition at_step G P E (HM:derives G (A.conditions P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 1 (worker_bound (A.core P)) G _ HM) as PM;unfold raise in PM;rewrite A.cond_ren in PM.
 pose proof (push 1 (worker_bound (A.core P)) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (point_step _ (A.up_parameters 1 P));[apply under;exact PM|apply under;exact PP|apply here].
Defined.
Definition all_maps G P (HM:derives G (A.conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite A.cond_ren in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition from_shift G P E F (HM:derives G (A.conditions P)) (HF:derives G (envshift (A.core P) E F)) : derives G (related P E F).
Proof. pose proof (all_elim G _ E (all_maps G P HM)) as HP;rewrite property_inst in HP;exact (use_at G P E F HP HF). Defined.
Definition start G P E F (m:derives G (A.conditions P)) (map:derives G (envshift (A.core P) E F))
 (zero_row:derives G (ArithmeticCheckerFacts.fact (completion_table (A.core P)) (Succ (completion_bound (A.core P))) Natural [Zero;Zero]))
 (left:derives G (Le (binary GExtend E (A.seed P)) (A.width P))) (right:derives G (Le (binary GExtend F (unary TVar Zero)) (A.width P))):
 derives G (A.related P Zero (A.seed P) (binary GExtend E (A.seed P)) (binary GExtend F (unary TVar Zero))).
Proof. eapply Rel.selected;[eapply and_left;eapply and_right;exact m|exact (from_shift G P E F m map)|exact zero_row|
 eapply A.head_bound;[apply zero|do 2 eapply and_right;exact m|exact left|exact right]]. Defined.
End ArithmeticFusedIndexedNestedSeed.
Print Assumptions ArithmeticFusedIndexedNestedSeed.start.
