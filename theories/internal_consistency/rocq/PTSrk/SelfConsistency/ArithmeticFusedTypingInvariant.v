(** The entry used for least-table induction on normalized typing, including
    its hidden classifier premises. For each actual source typing this entry
    quantifies over all eligible destination contexts and environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets
 ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedWorkerRow ArithmeticFusedWorkerLeaves ArithmeticArgumentPruning ArithmeticNumericEnvelopes.
Module ArithmeticFusedTypingInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition spec P N J B r k C t A:=alls 4 (ArithmeticFusedWorkerRow.radius P N J)
 (ArithmeticFusedWorkerRow.point (up_parameters 4 P) (up_parameters 4 N) (up 4 J) (up 4 B) (up 4 r)
 (up 4 k) (up 4 C) (Var 0) (Var 1) (Var 2) (up 4 t) (up 4 A) (Var 3)).
Definition code_case P N J B r x k C t A:=Imp (Eq x (query Typing [k;C;t;A])) (spec P N J B r k C t A).
Definition at_code P N J B r x:=alls 4 (normal_bound P)
 (code_case (up_parameters 4 P) (up_parameters 4 N) (up 4 J) (up 4 B) (up 4 r) (up 4 x)
 (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P N J B r:=at_code (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term J) (shift_term B) (shift_term r) (Var 0).
Definition candidate P N J B r Q:=ArithmeticFiniteSets.realizes
 (ArithmeticRememberedInvariant.remember (normal_table P) (property P N J B r)) Q (Succ (normal_bound P)).
Lemma spec_bounded P N J B r k C t A : bounded (spec P N J B r k C t A).
Proof. apply alls_bounded,ArithmeticFusedWorkerRow.point_bounded. Qed.
Lemma case_bounded P N J B r x k C t A : bounded (code_case P N J B r x k C t A).
Proof. apply bounded_imp;[constructor|apply spec_bounded]. Qed.
Lemma at_bounded P N J B r x : bounded (at_code P N J B r x).
Proof. apply alls_bounded,case_bounded. Qed.
Lemma spec_rename P N J B r k C t A f : rename_formula f (spec P N J B r k C t A)=
 spec (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. unfold spec;rewrite all_block_rename,ArithmeticFusedWorkerRow.point_rename,!up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma code_case_rename P N J B r x k C t A f : rename_formula f (code_case P N J B r x k C t A)=
 code_case (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r) (rename_term f x) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. unfold code_case,query;cbn [rename_formula];rewrite invoke_rename,spec_rename;reflexivity. Qed.
Lemma at_code_rename P N J B r x f : rename_formula f (at_code P N J B r x)=
 at_code (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r) (rename_term f x).
Proof. unfold at_code;rewrite all_block_rename,code_case_rename,!up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma spec_subst P N J B r k C t A f : subst_formula f (spec P N J B r k C t A)=
 spec (subst_parameters f P) (subst_parameters f N) (subst_term f J) (subst_term f B) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticFusedWorkerRow.point_subst,!up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma code_case_subst P N J B r x k C t A f : subst_formula f (code_case P N J B r x k C t A)=
 code_case (subst_parameters f P) (subst_parameters f N) (subst_term f J) (subst_term f B) (subst_term f r) (subst_term f x) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A).
Proof. unfold code_case,query;cbn [subst_formula];rewrite invoke_subst,spec_subst;reflexivity. Qed.
Lemma at_code_subst P N J B r x f : subst_formula f (at_code P N J B r x)=
 at_code (subst_parameters f P) (subst_parameters f N) (subst_term f J) (subst_term f B) (subst_term f r) (subst_term f x).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,code_case_subst,!up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst P N J B r x : inst x (property P N J B r)=at_code P N J B r x.
Proof. unfold property,inst;rewrite at_code_subst,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P N J B r f : rename_formula (lift_rename f) (property P N J B r)=
 property (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r).
Proof. unfold property;rewrite at_code_rename,!parameters_shift,!rename_shift;reflexivity. Qed.
Lemma candidate_rename P N J B r Q f : rename_formula f (candidate P N J B r Q)=
 candidate (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r) (rename_term f Q).
Proof. unfold candidate;rewrite realizes_rename,remember_rename,property_rename;reflexivity. Qed.
Local Definition equal_k G P N J B r k C t A k2 (H:derives G (Eq k k2))
 (HP:derives G (spec P N J B r k C t A)) : derives G (spec P N J B r k2 C t A).
Proof.
 pose proof (eq_subst G k k2 (spec (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term J) (shift_term B) (shift_term r) (Var 0) (shift_term C) (shift_term t) (shift_term A))) as HE.
 unfold inst in HE;rewrite !spec_subst,!parameters_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Local Definition equal_C G P N J B r k C t A C2 (H:derives G (Eq C C2))
 (HP:derives G (spec P N J B r k C t A)) : derives G (spec P N J B r k C2 t A).
Proof.
 pose proof (eq_subst G C C2 (spec (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term J) (shift_term B) (shift_term r) (shift_term k) (Var 0) (shift_term t) (shift_term A))) as HE.
 unfold inst in HE;rewrite !spec_subst,!parameters_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Local Definition equal_t G P N J B r k C t A t2 (H:derives G (Eq t t2))
 (HP:derives G (spec P N J B r k C t A)) : derives G (spec P N J B r k C t2 A).
Proof.
 pose proof (eq_subst G t t2 (spec (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term J) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (Var 0) (shift_term A))) as HE.
 unfold inst in HE;rewrite !spec_subst,!parameters_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Local Definition equal_A G P N J B r k C t A A2 (H:derives G (Eq A A2))
 (HP:derives G (spec P N J B r k C t A)) : derives G (spec P N J B r k C t A2).
Proof.
 pose proof (eq_subst G A A2 (spec (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term J) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (shift_term t) (Var 0))) as HE.
 unfold inst in HE;rewrite !spec_subst,!parameters_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Definition introduce G P N J B r k C t A (H:derives G (spec P N J B r k C t A)) :
 derives G (at_code P N J B r (query Typing [k;C;t;A])).
Proof.
 pose proof (push 4 (normal_bound P) G _ H) as HH;unfold raise in HH;rewrite spec_rename in HH.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?K) _=>pose proof (here K F) as HE end.
 unfold up,query in HE;rewrite invoke_rename in HE.
 eapply equal_A;[exact (argument _ _ _ _ _ 3 HE)|].
 eapply equal_t;[exact (argument _ _ _ _ _ 2 HE)|].
 eapply equal_C;[exact (argument _ _ _ _ _ 1 HE)|].
 eapply equal_k;[exact (argument _ _ _ _ _ 0 HE)|apply under;exact HH].
Defined.
Definition other G P N J B r op xs (HO:opcode_number op<>opcode_number (slot Typing)) :
 derives G (at_code P N J B r (invoke op xs)).
Proof.
 unfold at_code,code_case,up;rewrite invoke_rename.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply different_calls;[exact HO|apply here].
Defined.
Definition extract G P N J B r Q k C t A (HR:derives G (candidate P N J B r Q))
 (HF:derives G (fact Q (Succ (normal_bound P)) (slot Typing) [k;C;t;A])) : derives G (spec P N J B r k C t A).
Proof.
 pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
 pose (f:=fun i=>match i with 0=>A|1=>t|2=>C|_=>k end).
 assert (HB:forall i,i<4->derives G (Le (f i) (normal_bound P))).
 { intros [|[|[|[|i]]]] Hi;try lia;unfold f;apply reflects;
   first [exact (field_bound G _ _ (slot Typing) [k;C;t;A] 3 HF)|
    exact (field_bound G _ _ (slot Typing) [k;C;t;A] 2 HF)|exact (field_bound G _ _ (slot Typing) [k;C;t;A] 1 HF)|
    exact (field_bound G _ _ (slot Typing) [k;C;t;A] 0 HF)]. }
 pose proof (assigned 4 G (normal_bound P) _ f HB HP) as H.
 rewrite code_case_subst,!parameters_assign,!assign_up in H;apply (imp_elim _ _ _ H),eq_reflexivity.
Defined.
Lemma setup_rename P N J B f : rename_formula f (ArithmeticFusedWorkerLeaves.setup P N J B)=
 ArithmeticFusedWorkerLeaves.setup (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B).
Proof. unfold ArithmeticFusedWorkerLeaves.setup;cbn [rename_formula];rewrite !conditions_rename,ArithmeticNumericEnvelopes.head_limit_rename;reflexivity. Qed.
Definition sort G P N J B r k C a i (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B))
 (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i])) :
 derives G (at_code P N J B r (query Typing [k;C;unary TSort a;unary TSort (nc 0)])).
Proof.
 apply introduce.
 pose proof (push 4 (ArithmeticFusedWorkerRow.radius P N J) G _ HM) as PM;unfold raise in PM;rewrite setup_rename in PM.
 pose proof (push 4 (ArithmeticFusedWorkerRow.radius P N J) G _ HI) as PI;unfold raise in PI;rewrite fact_rename in PI;cbn [map rename_term] in PI.
 unfold spec,up;rewrite !ArithmeticArgumentPruning.unary_rename.
 apply ArithmeticBoundedQuantifierBlocks.introduce;eapply ArithmeticFusedWorkerLeaves.sort;[exact PM|exact PI].
Defined.
Definition variable G P N J B r k C a i A (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B))
 (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup P C i A)) (HK:derives G (Le (Succ i) k)) :
 derives G (at_code P N J B r (query Typing [k;C;unary TVar a;A])).
Proof.
 apply introduce.
 pose proof (push 4 (ArithmeticFusedWorkerRow.radius P N J) G _ HM) as PM;unfold raise in PM;rewrite setup_rename in PM.
 pose proof (push 4 (ArithmeticFusedWorkerRow.radius P N J) G _ HI) as PI;unfold raise in PI;rewrite fact_rename in PI;cbn [map rename_term] in PI.
 pose proof (push 4 (ArithmeticFusedWorkerRow.radius P N J) G _ HL) as PL;unfold raise in PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (push 4 (ArithmeticFusedWorkerRow.radius P N J) G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 unfold spec,up;rewrite !ArithmeticArgumentPruning.unary_rename.
 apply ArithmeticBoundedQuantifierBlocks.introduce;eapply ArithmeticFusedWorkerLeaves.variable;[exact PM|exact PI|exact PL|exact PK].
Defined.
End ArithmeticFusedTypingInvariant.
Print Assumptions ArithmeticFusedTypingInvariant.extract.
Print Assumptions ArithmeticFusedTypingInvariant.sort.
Print Assumptions ArithmeticFusedTypingInvariant.variable.
