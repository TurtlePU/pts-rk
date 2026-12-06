(** Introduction and elimination for the concrete joint Wf/Typing
    property. Recursive candidate facts retain original membership. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments
  ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticRememberedInvariant
  ArithmeticTypingShiftSetup ArithmeticTypingShiftSyntax.
Module ArithmeticTypingShiftInvariant.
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
  ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax.
Definition candidate P Q:=realizes (remember (src_aux P) (property P)) Q (Succ (src_bound P)).
Lemma candidate_rename P Q f : rename_formula f (candidate P Q)=candidate (rename_parameters f P) (rename_term f Q).
Proof. unfold candidate;rewrite realizes_rename,remember_rename,property_rename;reflexivity. Qed.
Definition original_fact G P Q op xs (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot op) xs)) :
  derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs).
Proof. exact (ArithmeticRememberedInvariant.original_fact G _ _ _ _ _ _ HR HF). Defined.
Definition wf_n_equal G P n D n' (HE:derives G (Eq n n'))
  (HP:derives G (wf_result P n D)) : derives G (wf_result P n' D).
Proof.
  pose proof (eq_subst G n n' (wf_result (rename_parameters Datatypes.S P) (Var 0) (shift_term D))) as H.
  unfold inst in H;rewrite !wf_result_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
  rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition wf_D_equal G P n D D' (HE:derives G (Eq D D'))
  (HP:derives G (wf_result P n D)) : derives G (wf_result P n D').
Proof.
  pose proof (eq_subst G D D' (wf_result (rename_parameters Datatypes.S P) (shift_term n) (Var 0))) as H.
  unfold inst in H;rewrite !wf_result_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
  rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition wf_result_equal G P n D n' D'
  (Hn:derives G (Eq n n')) (HD:derives G (Eq D D'))
  (HP:derives G (wf_result P n D)) : derives G (wf_result P n' D').
Proof.
  eapply wf_D_equal;[exact HD|eapply wf_n_equal;[exact Hn|exact HP]].
Defined.
Definition wf_at_intro G P n D (H:derives G (wf_result P n D)) :
  derives G (wf_at P (query Wf [n;D])).
Proof.
  pose proof (push 2 (src_bound P) G _ H) as HH;unfold raise in HH;rewrite wf_result_rename in HH.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HE end.
  unfold up,query in HE;rewrite invoke_rename in HE.
  eapply wf_result_equal;[exact (argument _ _ _ _ _ 0 HE)|exact (argument _ _ _ _ _ 1 HE)|apply under;exact HH].
Defined.
Definition wf_other G P op xs (HO:opcode_number op<>opcode_number (slot Wf)) :
  derives G (wf_at P (invoke op xs)).
Proof.
  unfold wf_at,wf_case,up;rewrite invoke_rename.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
  eapply different_calls;[exact HO|apply here].
Defined.
Definition typing_n_equal G P n D t A n' (HE:derives G (Eq n n'))
  (HP:derives G (typing_result P n D t A)) : derives G (typing_result P n' D t A).
Proof.
  pose proof (eq_subst G n n' (typing_result (rename_parameters Datatypes.S P) (Var 0) (shift_term D) (shift_term t) (shift_term A))) as H.
  unfold inst in H;rewrite !typing_result_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
  rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition typing_D_equal G P n D t A D' (HE:derives G (Eq D D'))
  (HP:derives G (typing_result P n D t A)) : derives G (typing_result P n D' t A).
Proof.
  pose proof (eq_subst G D D' (typing_result (rename_parameters Datatypes.S P) (shift_term n) (Var 0) (shift_term t) (shift_term A))) as H.
  unfold inst in H;rewrite !typing_result_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
  rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition typing_t_equal G P n D t A t' (HE:derives G (Eq t t'))
  (HP:derives G (typing_result P n D t A)) : derives G (typing_result P n D t' A).
Proof.
  pose proof (eq_subst G t t' (typing_result (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (Var 0) (shift_term A))) as H.
  unfold inst in H;rewrite !typing_result_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
  rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition typing_A_equal G P n D t A A' (HE:derives G (Eq A A'))
  (HP:derives G (typing_result P n D t A)) : derives G (typing_result P n D t A').
Proof.
  pose proof (eq_subst G A A' (typing_result (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term t) (Var 0))) as H.
  unfold inst in H;rewrite !typing_result_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
  rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition typing_result_equal G P n D t A n' D' t' A'
  (Hn:derives G (Eq n n')) (HD:derives G (Eq D D')) (Ht:derives G (Eq t t')) (HA:derives G (Eq A A'))
  (HP:derives G (typing_result P n D t A)) : derives G (typing_result P n' D' t' A').
Proof.
  eapply typing_A_equal;[exact HA|eapply typing_t_equal;[exact Ht|eapply typing_D_equal;[exact HD|eapply typing_n_equal;[exact Hn|exact HP]]]].
Defined.
Definition typing_at_intro G P n D t A (H:derives G (typing_result P n D t A)) :
  derives G (typing_at P (query Typing [n;D;t;A])).
Proof.
  pose proof (push 4 (src_bound P) G _ H) as HH;unfold raise in HH;rewrite typing_result_rename in HH.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HE end.
  unfold up,query in HE;rewrite invoke_rename in HE.
  eapply typing_result_equal;[exact (argument _ _ _ _ _ 0 HE)|exact (argument _ _ _ _ _ 1 HE)|exact (argument _ _ _ _ _ 2 HE)|exact (argument _ _ _ _ _ 3 HE)|apply under;exact HH].
Defined.
Definition typing_other G P op xs (HO:opcode_number op<>opcode_number (slot Typing)) :
  derives G (typing_at P (invoke op xs)).
Proof.
  unfold typing_at,typing_case,up;rewrite invoke_rename.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
  eapply different_calls;[exact HO|apply here].
Defined.
Definition wf_intro G P n D (H:derives G (wf_result P n D)) :
  derives G (inst (query Wf [n;D]) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply wf_at_intro;exact H|apply typing_other;discriminate]. Defined.
Definition typing_intro G P n D t A (H:derives G (typing_result P n D t A)) :
  derives G (inst (query Typing [n;D;t;A]) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply wf_other;discriminate|apply typing_at_intro;exact H]. Defined.
Definition other_intro G P op xs (HW:opcode_number op<>opcode_number (slot Wf))
  (HT:opcode_number op<>opcode_number (slot Typing)) : derives G (inst (invoke op xs) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply wf_other;exact HW|apply typing_other;exact HT]. Defined.
Definition wf_extract G P Q n D (HP:derives G (wf_at P (query Wf [n;D])))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Wf) [n;D])) :
  derives G (wf_result P n D).
Proof.
  pose (f:=fun i=>match i with 0=>D|_=>n end).
  assert (HB:forall i,i<2->derives G (Le (f i) (src_bound P))).
  { intros [|[|i]] Hi;try lia;unfold f;apply reflects;
    [exact (field_bound G _ _ (slot Wf) [n;D] 1 HF)|exact (field_bound G _ _ (slot Wf) [n;D] 0 HF)]. }
  pose proof (assigned 2 G (src_bound P) _ f HB HP) as HH;rewrite wf_case_subst,parameters_assign,assign_up in HH.
  apply (imp_elim _ _ _ HH),eq_reflexivity.
Defined.
Definition wf_induction G P Q n D (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Wf) [n;D])) :
  derives G (wf_result P n D).
Proof.
  pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
  eapply wf_extract;[eapply and_left;exact HP|exact HF].
Defined.
Definition typing_extract G P Q n D t A (HP:derives G (typing_at P (query Typing [n;D;t;A])))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (typing_result P n D t A).
Proof.
  pose (f:=fun i=>match i with 0=>A|1=>t|2=>D|_=>n end).
  assert (HB:forall i,i<4->derives G (Le (f i) (src_bound P))).
  { intros [|[|[|[|i]]]] Hi;try lia;unfold f;apply reflects;
    [exact (field_bound G _ _ (slot Typing) [n;D;t;A] 3 HF)|exact (field_bound G _ _ (slot Typing) [n;D;t;A] 2 HF)|exact (field_bound G _ _ (slot Typing) [n;D;t;A] 1 HF)|exact (field_bound G _ _ (slot Typing) [n;D;t;A] 0 HF)]. }
  pose proof (assigned 4 G (src_bound P) _ f HB HP) as HH;rewrite typing_case_subst,parameters_assign,assign_up in HH.
  apply (imp_elim _ _ _ HH),eq_reflexivity.
Defined.
Definition typing_induction G P Q n D t A (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (typing_result P n D t A).
Proof.
  pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
  eapply typing_extract;[eapply and_right;exact HP|exact HF].
Defined.
Definition use_wf G P n D k E (HP:derives G (wf_result P n D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E]).
Proof.
  pose (f:=fun i=>match i with 0=>E|_=>k end).
  assert (HB:forall i,i<2->derives G (Le (f i) (context_bound P))).
  { intros [|[|i]] Hi;try lia;unfold f;apply reflects;
    [exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|exact (field_bound G _ _ Context [n;D;k;E] 2 HI)]. }
  pose proof (assigned 2 G (context_bound P) _ f HB HP) as HH;rewrite wf_point_subst,parameters_assign,!assign_up in HH.
  exact (imp_elim _ _ _ HH HI).
Defined.
Definition use_typing G P n D t A k E u B (HP:derives G (typing_result P n D t A))
  (HC:derives G (Le (shift_bound P) (context_bound P)))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Succ n;E;u;B])).
Proof.
  pose (f:=fun i=>match i with 0=>B|1=>u|2=>E|_=>k end).
  assert (HB:forall i,i<4->derives G (Le (f i) (context_bound P))).
  { intros [|[|[|[|i]]]] Hi;try lia;unfold f.
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [k;A;B] 2 HT)|exact HC].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [k;t;u] 2 HS)|exact HC].
    - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI).
    - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 2 HI). }
  pose proof (assigned 4 G (context_bound P) _ f HB HP) as HH;rewrite typing_point_subst,parameters_assign,!assign_up in HH.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ HH HI) HS) HT).
Defined.
Definition property_equal G P x y (HE:derives G (Eq x y))
  (HP:derives G (inst x (property P))) : derives G (inst y (property P)).
Proof. exact (eq_subst G x y (property P) HE HP). Defined.
End ArithmeticTypingShiftInvariant.
Print Assumptions ArithmeticTypingShiftInvariant.wf_intro.
Print Assumptions ArithmeticTypingShiftInvariant.typing_intro.
Print Assumptions ArithmeticTypingShiftInvariant.wf_induction.
Print Assumptions ArithmeticTypingShiftInvariant.typing_induction.
Print Assumptions ArithmeticTypingShiftInvariant.use_typing.
