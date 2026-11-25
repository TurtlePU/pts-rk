(** Extract a particular accepted generating node for an arbitrary originally typed source subject, across any number of final conversions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticHornOperatorActions ArithmeticClauseAssignments ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticBoundedBlockSubstitution ArithmeticBoundedHornOperator ArithmeticCheckerInversion.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGenerationRules.
Module ArithmeticTypedSourceGeneration.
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
Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCheckerRules.ArithmeticCheckerRules.
Import ArithmeticTypedSourceGenerationRules.ArithmeticTypedSourceGenerationRules.
Definition fields (V R k D t K:term) (i:nat):=match i with 0=>V|1=>R|2=>k|3=>D|4=>t|_=>K end.
Definition claim (p:nat->term) T:=tj (p 2) (p 3) (p 4) T.
Definition accepted p c T:=fact (p 1) (Succ (p 0)) Tree [c;claim p T].
Definition point p c T r cs js:=And (Le c (p 5)) (And (accepted p c T)
 (And (node_point (p 0) (p 1) c (claim p T) r cs js) (genuine (p 0) (p 1) (p 2) (p 3) (p 4) T r js))).
Definition generation p:=ArithmeticBoundedQuantifierBlocks.exists_block 5 (p 0)
 (point (fun j=>up 5 (p j)) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma claim_rename p T f : rename_term f (claim p T)=claim (fun j=>rename_term f (p j)) (rename_term f T).
Proof. apply tj_rename. Qed.
Lemma accepted_rename p c T f : rename_formula f (accepted p c T)=accepted (fun j=>rename_term f (p j)) (rename_term f c) (rename_term f T).
Proof. unfold accepted;rewrite fact_rename;cbn [map rename_term];rewrite claim_rename;reflexivity. Qed.
Lemma point_rename p c T r cs js f : rename_formula f (point p c T r cs js)=point (fun j=>rename_term f (p j)) (rename_term f c) (rename_term f T) (rename_term f r) (rename_term f cs) (rename_term f js).
Proof. unfold point;cbn [rename_formula];rewrite accepted_rename,node_point_rename,genuine_rename,claim_rename;reflexivity. Qed.
Lemma point_subst p c T r cs js f : subst_formula f (point p c T r cs js)=point (fun j=>subst_term f (p j)) (subst_term f c) (subst_term f T) (subst_term f r) (subst_term f cs) (subst_term f js).
Proof. unfold point,accepted;cbn [subst_formula];rewrite fact_subst,node_point_subst,genuine_subst;reflexivity. Qed.
Lemma generation_rename p f : rename_formula f (generation p)=generation (fun j=>rename_term f (p j)).
Proof. unfold generation;rewrite block_rename,point_rename;unfold point,accepted,claim;rewrite !up_rename;reflexivity. Qed.
Lemma generation_subst p f : subst_formula f (generation p)=generation (fun j=>subst_term f (p j)).
Proof. unfold generation;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst;unfold point,accepted,claim;rewrite !lifted_up;reflexivity. Qed.
Definition row p c T:=Imp (accepted p c T) (Imp (Le c (p 5)) (generation p)).
Definition at_code p c:=ArithmeticBoundedQuantifierBlocks.alls 1 (p 0) (row (fun j=>up 1 (p j)) (up 1 c) (Var 0)).
Definition property p:=at_code (fun j=>shift_term (p j)) (Var 0).
Lemma row_rename p c T f : rename_formula f (row p c T)=row (fun j=>rename_term f (p j)) (rename_term f c) (rename_term f T).
Proof. unfold row;cbn [rename_formula];rewrite accepted_rename,generation_rename;reflexivity. Qed.
Lemma row_subst p c T f : subst_formula f (row p c T)=row (fun j=>subst_term f (p j)) (subst_term f c) (subst_term f T).
Proof. unfold row,accepted;cbn [subst_formula];rewrite fact_subst,generation_subst;reflexivity. Qed.
Lemma at_rename p c f : rename_formula f (at_code p c)=at_code (fun j=>rename_term f (p j)) (rename_term f c).
Proof. unfold at_code;rewrite all_block_rename,row_rename,up_rename;unfold row,generation,point,accepted,claim;rewrite !up_rename;reflexivity. Qed.
Lemma at_subst p c f : subst_formula f (at_code p c)=at_code (fun j=>subst_term f (p j)) (subst_term f c).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,row_subst,lifted_up;unfold row,generation,point,accepted,claim;rewrite !lifted_up;reflexivity. Qed.
Lemma prop_inst p c : inst c (property p)=at_code p c.
Proof. unfold property,inst;rewrite at_subst;unfold at_code,row,generation,point,accepted,claim;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma binding p f : rename_formula (lift_rename f) (property p)=property (fun j=>rename_term f (p j)).
Proof. unfold property;rewrite at_rename;unfold at_code,row,generation,point,accepted,claim;rewrite !rename_shift;reflexivity. Qed.
Lemma past_prop p : past (property p)=before (property (fun j=>shift_term (p j))) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite binding;reflexivity. Qed.
Lemma property_bounded p : bounded (property p).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply exists_bounded]].
 apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply bounded_and;[|apply genuine_bounded]]].
 apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Definition t_bound G p c T (H:derives G (accepted p c T)) : derives G (Le T (p 0)).
Proof.
 eapply transitive;[|apply reflects;exact (field_bound G (p 1) (Succ (p 0)) Tree [c;claim p T] 1 H)].
 unfold claim,tj,unary;do 3 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]);apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition stop G p c T r cs js (B:derives G (Le c (p 5))) (H:derives G (accepted p c T))
 (N:derives G (node_point (p 0) (p 1) c (claim p T) r cs js)) (F:derives G (genuine (p 0) (p 1) (p 2) (p 3) (p 4) T r js)) : derives G (generation p).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ N)) as NR;pose proof (and_right _ _ _ (and_right _ _ _ N)) as NC.
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>match i with 0=>js|1=>cs|2=>r|3=>T|_=>c end)).
 - intros [|[|[|[|[|i]]]]] Hi;try lia.
   + apply reflects;exact (field_bound _ _ _ _ _ 1 NC).
   + apply reflects;exact (field_bound _ _ _ _ _ 0 NC).
   + apply reflects;exact (field_bound _ _ _ _ _ 0 NR).
   + exact (t_bound G p c T H).
   + apply reflects;exact (field_bound _ _ _ _ _ 0 H).
 - rewrite point_subst;unfold point,accepted,claim;rewrite !assign_up;apply and_intro;[exact B|apply and_intro;[exact H|apply and_intro;assumption]].
Defined.
Definition prior G p c x T (P:derives G (before (property p) c)) (B:derives G (Le (Succ x) c))
 (H:derives G (accepted p x T)) (K:derives G (Le c (p 5))) : derives G (generation p).
Proof.
 pose proof (use_row _ _ _ _ P B) as Q;rewrite prop_inst in Q.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G (p 0) _ (fun _=>T) (fun _ _=>t_bound G p x T H) Q) as D.
 rewrite row_subst,assign_up in D;unfold row,generation,point,accepted,claim in D;rewrite !assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D H) (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ B) K)).
Defined.
Definition follow_head G p c cs T js (M:derives G (model (p 0) (p 1) (Succ (p 0)))) (P:derives G (before (property p) c))
 (H:derives G (fact (p 1) (Succ (p 0)) Children [cs;pair_term (claim p T) js]))
 (BC:derives G (Le cs c)) (BK:derives G (Le c (p 5))) : derives G (generation p).
Proof.
 pose proof (unpack_head G (p 0) (p 1) cs (claim p T) js M H) as Z.
 pose proof (push 2 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,binding in PP.
 pose proof (push 2 (p 0) G _ BC) as PC;pose proof (push 2 (p 0) G _ BK) as PK.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite generation_rename.
 eapply (prior _ (fun j=>up 2 (p j)) (up 2 c) (Var 1) (up 2 T));[apply under;exact PP| |eapply and_left;eapply and_right;apply here|apply under;exact PK].
 eapply transitive;[|apply under;exact PC];eapply right_equality;[eapply and_left;apply here|apply ArithmeticPairDeductions.left_bound].
Defined.
Definition follow G p c cs T js (M:derives G (model (p 0) (p 1) (Succ (p 0)))) (P:derives G (before (property p) c))
 (H:derives G (fact (p 1) (Succ (p 0)) Children [cs;js])) (C:derives G (converted (p 0) (p 2) (p 3) (p 4) T js))
 (BC:derives G (Le cs c)) (BK:derives G (Le c (p 5))) : derives G (generation p).
Proof.
 pose proof (push 2 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,binding in PP.
 pose proof (push 2 (p 0) G _ BC) as PC;pose proof (push 2 (p 0) G _ BK) as PK.
 pose proof (push 2 (p 0) G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 (p 0) G _ H) as PH;unfold raise in PH;rewrite fact_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact C];unfold raise;rewrite generation_rename.
 eapply (follow_head _ (fun j=>up 2 (p j)) (up 2 c) (up 2 cs) (Var 1) (codes [ej (up 2 (p 2)) (up 2 (p 3)) (Var 1) (up 2 T) (unary TSort (Var 0))]));
 [apply under;exact PM|apply under;exact PP| |apply under;exact PC|apply under;exact PK].
 eapply two_equal;[apply eq_reflexivity|apply symmetry;apply here|apply under;exact PH].
Defined.
Definition open_node G p c T r cs js (M:derives G (model (p 0) (p 1) (Succ (p 0)))) (P:derives G (before (property p) c))
 (H:derives G (accepted p c T)) (N:derives G (node_point (p 0) (p 1) c (claim p T) r cs js)) (B:derives G (Le c (p 5))) :
 derives G (generation p).
Proof.
 eapply or_elim;[eapply ArithmeticTypedSourceGenerationRules.view;[exact M|eapply and_left;eapply and_right;exact N]| |].
 - eapply stop;[apply under;exact B|apply under;exact H|apply under;exact N|apply here].
 - eapply follow;[apply under;exact M|apply under;exact P|apply under;do 2 eapply and_right;exact N|apply here| |apply under;exact B].
   apply under;eapply right_equality;[eapply and_left;exact N|].
   eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition inspect G p c T (M:derives G (model (p 0) (p 1) (Succ (p 0)))) (P:derives G (before (property p) c))
 (H:derives G (accepted p c T)) (B:derives G (Le c (p 5))) : derives G (generation p).
Proof.
 pose proof (unpack_node G (p 0) (p 1) c (claim p T) M H) as Z.
 pose proof (push 3 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,binding in PP.
 pose proof (push 3 (p 0) G _ B) as PB;pose proof (push 3 (p 0) G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 (p 0) G _ H) as PH;unfold raise in PH;rewrite accepted_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite generation_rename.
 eapply (open_node _ (fun j=>up 3 (p j)) (up 3 c) (up 3 T) (Var 2) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PP|apply under;exact PH|apply here|apply under;exact PB].
Defined.
Theorem all_codes G p (M:derives G (model (p 0) (p 1) (Succ (p 0)))) : derives G (All (property p)).
Proof.
 apply course_of_values;[apply property_bounded|].
 pose proof (renaming _ _ S M) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;match goal with |-derives ?C _=>assert (P:derives C (before (property (fun j=>shift_term (p j))) (Var 0))) by
 (refine (eq_rect _ (fun A=>derives C A) _ _ (past_prop p));apply here);
 pose proof (push 1 (shift_term (p 0)) C _ P) as PP;pose proof (push 1 (shift_term (p 0)) C _ (under _ _ _ PM)) as PQ end.
 unfold raise in PP,PQ;rewrite before_rename,binding in PP;rewrite model_rename in PQ.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (inspect _ (fun j=>up 1 (shift_term (p j))) (up 1 (Var 0)) (Var 0));[do 2 apply under;exact PQ|do 2 apply under;exact PP|apply under,here|apply here].
Qed.
Theorem expose G V R k D t c T (M:derives G (model V R (Succ V))) (H:derives G (fact R (Succ V) Tree [c;tj k D t T])) :
 derives G (generation (fields V R k D t c)).
Proof.
 pose (p:=fields V R k D t c).
 pose proof (all_elim _ _ c (all_codes G p M)) as Q;rewrite prop_inst in Q.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G (p 0) _ (fun _=>T) (fun _ _=>t_bound G p c T H) Q) as E.
 rewrite row_subst,assign_up in E;unfold row,generation,point,accepted,claim in E;rewrite !assign_up in E.
 exact (imp_elim _ _ _ (imp_elim _ _ _ E H) (reflexive _ c)).
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7 (let V:=Var 6 in let R:=Var 5 in let k:=Var 4 in let D:=Var 3 in let t:=Var 2 in let c:=Var 1 in let T:=Var 0 in
 Imp (model V R (Succ V)) (Imp (fact R (Succ V) Tree [c;tj k D t T]) (generation (fields V R k D t c)))).
Theorem universal : derives [] sentence.
Proof. do 7 apply all_intro;do 2 apply imp_intro;eapply expose;[apply under,here|apply here]. Qed.
End ArithmeticTypedSourceGeneration.
Print Assumptions ArithmeticTypedSourceGeneration.expose.
Print Assumptions ArithmeticTypedSourceGeneration.universal.
