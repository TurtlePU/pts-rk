(** The constructed truth-table invariant retains original worker facts
    and exposes exactly the three bounded functionality conclusions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.
Module ArithmeticHereditaryFunctionInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallArguments.ArithmeticCallArguments ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax.
Definition candidate P Q:=realizes (remember (worker_table P) (property P)) Q (Succ (worker_bound P)).
Lemma candidate_rename P Q rho : rename_formula rho (candidate P Q)=candidate (rename_parameters rho P) (rename_term rho Q).
Proof. unfold candidate;rewrite realizes_rename,remember_rename,property_rename;reflexivity. Qed.
Definition original_fact G P Q op xs (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot op) xs)) :
  derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs).
Proof. exact (ArithmeticRememberedInvariant.original_fact G _ _ _ _ _ _ HR HF). Defined.
Definition replace_result_equal G P r n E t v r' n' E' t' v'
  (Hr:derives G (Eq r r')) (Hn:derives G (Eq n n')) (HE:derives G (Eq E E')) (Ht:derives G (Eq t t')) (Hv:derives G (Eq v v'))
  (HP:derives G (replace_result P r n E t v)) : derives G (replace_result P r' n' E' t' v').
Proof.
  pose proof (eq_subst G r r' (replace_result (rename_parameters Datatypes.S P) (Var 0) (shift_term n) (shift_term E) (shift_term t) (shift_term v))) as H0.
  unfold inst in H0;rewrite !replace_result_subst,!parameters_inst in H0;cbn [subst_term replace_zero] in H0;rewrite !instantiate_shift_term in H0.
  pose proof (H0 Hr HP) as D0.
  pose proof (eq_subst G n n' (replace_result (rename_parameters Datatypes.S P) (shift_term r') (Var 0) (shift_term E) (shift_term t) (shift_term v))) as H1.
  unfold inst in H1;rewrite !replace_result_subst,!parameters_inst in H1;cbn [subst_term replace_zero] in H1;rewrite !instantiate_shift_term in H1.
  pose proof (H1 Hn D0) as D1.
  pose proof (eq_subst G E E' (replace_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term n') (Var 0) (shift_term t) (shift_term v))) as H2.
  unfold inst in H2;rewrite !replace_result_subst,!parameters_inst in H2;cbn [subst_term replace_zero] in H2;rewrite !instantiate_shift_term in H2.
  pose proof (H2 HE D1) as D2.
  pose proof (eq_subst G t t' (replace_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term n') (shift_term E') (Var 0) (shift_term v))) as H3.
  unfold inst in H3;rewrite !replace_result_subst,!parameters_inst in H3;cbn [subst_term replace_zero] in H3;rewrite !instantiate_shift_term in H3.
  pose proof (H3 Ht D2) as D3.
  pose proof (eq_subst G v v' (replace_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term n') (shift_term E') (shift_term t') (Var 0))) as H4.
  unfold inst in H4;rewrite !replace_result_subst,!parameters_inst in H4;cbn [subst_term replace_zero] in H4;rewrite !instantiate_shift_term in H4.
  pose proof (H4 Hv D3) as D4.
  exact D4.
Defined.
Definition replace_at_intro G P r n E t v (H:derives G (replace_result P r n E t v)) : derives G (replace_at P (query Replace [r;n;E;t;v])).
Proof.
  pose proof (push 5 (worker_bound P) G _ H) as HH;unfold raise in HH;rewrite replace_result_rename in HH.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HE end.
  unfold up,query in HE;rewrite invoke_rename in HE.
  eapply replace_result_equal;[exact (argument _ _ _ _ _ 0 HE)|exact (argument _ _ _ _ _ 1 HE)|exact (argument _ _ _ _ _ 2 HE)|exact (argument _ _ _ _ _ 3 HE)|exact (argument _ _ _ _ _ 4 HE)|apply under;exact HH].
Defined.
Definition replace_other G P op xs (HO:opcode_number op<>opcode_number (slot Replace)) : derives G (replace_at P (invoke op xs)).
Proof. unfold replace_at,replace_case,up;rewrite invoke_rename;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
  eapply different_calls;[exact HO|apply here]. Defined.
Definition replace_extract G P Q r n E t v (HP:derives G (replace_at P (query Replace [r;n;E;t;v])))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v])) : derives G (replace_result P r n E t v).
Proof.
  pose (a:=fun i=>match i with 0=>v|1=>t|2=>E|3=>n|_=>r end).
  assert (HB:forall i,i<5->derives G (Le (a i) (worker_bound P))).
  { intros [|[|[|[|[|i]]]]] Hi;try lia;unfold a;apply reflects;
    [exact (field_bound G _ _ (slot Replace) [r;n;E;t;v] 4 HF)|exact (field_bound G _ _ (slot Replace) [r;n;E;t;v] 3 HF)|exact (field_bound G _ _ (slot Replace) [r;n;E;t;v] 2 HF)|exact (field_bound G _ _ (slot Replace) [r;n;E;t;v] 1 HF)|exact (field_bound G _ _ (slot Replace) [r;n;E;t;v] 0 HF)]. }
  pose proof (assigned 5 G (worker_bound P) _ a HB HP) as H;rewrite replace_case_subst,parameters_assign,assign_up in H.
  apply (imp_elim _ _ _ H),eq_reflexivity.
Defined.
Definition apply_result_equal G P r n f u v r' n' f' u' v'
  (Hr:derives G (Eq r r')) (Hn:derives G (Eq n n')) (Hf:derives G (Eq f f')) (Hu:derives G (Eq u u')) (Hv:derives G (Eq v v'))
  (HP:derives G (apply_result P r n f u v)) : derives G (apply_result P r' n' f' u' v').
Proof.
  pose proof (eq_subst G r r' (apply_result (rename_parameters Datatypes.S P) (Var 0) (shift_term n) (shift_term f) (shift_term u) (shift_term v))) as H0.
  unfold inst in H0;rewrite !apply_result_subst,!parameters_inst in H0;cbn [subst_term replace_zero] in H0;rewrite !instantiate_shift_term in H0.
  pose proof (H0 Hr HP) as D0.
  pose proof (eq_subst G n n' (apply_result (rename_parameters Datatypes.S P) (shift_term r') (Var 0) (shift_term f) (shift_term u) (shift_term v))) as H1.
  unfold inst in H1;rewrite !apply_result_subst,!parameters_inst in H1;cbn [subst_term replace_zero] in H1;rewrite !instantiate_shift_term in H1.
  pose proof (H1 Hn D0) as D1.
  pose proof (eq_subst G f f' (apply_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term n') (Var 0) (shift_term u) (shift_term v))) as H2.
  unfold inst in H2;rewrite !apply_result_subst,!parameters_inst in H2;cbn [subst_term replace_zero] in H2;rewrite !instantiate_shift_term in H2.
  pose proof (H2 Hf D1) as D2.
  pose proof (eq_subst G u u' (apply_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term n') (shift_term f') (Var 0) (shift_term v))) as H3.
  unfold inst in H3;rewrite !apply_result_subst,!parameters_inst in H3;cbn [subst_term replace_zero] in H3;rewrite !instantiate_shift_term in H3.
  pose proof (H3 Hu D2) as D3.
  pose proof (eq_subst G v v' (apply_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term n') (shift_term f') (shift_term u') (Var 0))) as H4.
  unfold inst in H4;rewrite !apply_result_subst,!parameters_inst in H4;cbn [subst_term replace_zero] in H4;rewrite !instantiate_shift_term in H4.
  pose proof (H4 Hv D3) as D4.
  exact D4.
Defined.
Definition apply_at_intro G P r n f u v (H:derives G (apply_result P r n f u v)) : derives G (apply_at P (query Apply [r;n;f;u;v])).
Proof.
  pose proof (push 5 (worker_bound P) G _ H) as HH;unfold raise in HH;rewrite apply_result_rename in HH.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HE end.
  unfold up,query in HE;rewrite invoke_rename in HE.
  eapply apply_result_equal;[exact (argument _ _ _ _ _ 0 HE)|exact (argument _ _ _ _ _ 1 HE)|exact (argument _ _ _ _ _ 2 HE)|exact (argument _ _ _ _ _ 3 HE)|exact (argument _ _ _ _ _ 4 HE)|apply under;exact HH].
Defined.
Definition apply_other G P op xs (HO:opcode_number op<>opcode_number (slot Apply)) : derives G (apply_at P (invoke op xs)).
Proof. unfold apply_at,apply_case,up;rewrite invoke_rename;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
  eapply different_calls;[exact HO|apply here]. Defined.
Definition apply_extract G P Q r n f u v (HP:derives G (apply_at P (query Apply [r;n;f;u;v])))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v])) : derives G (apply_result P r n f u v).
Proof.
  pose (a:=fun i=>match i with 0=>v|1=>u|2=>f|3=>n|_=>r end).
  assert (HB:forall i,i<5->derives G (Le (a i) (worker_bound P))).
  { intros [|[|[|[|[|i]]]]] Hi;try lia;unfold a;apply reflects;
    [exact (field_bound G _ _ (slot Apply) [r;n;f;u;v] 4 HF)|exact (field_bound G _ _ (slot Apply) [r;n;f;u;v] 3 HF)|exact (field_bound G _ _ (slot Apply) [r;n;f;u;v] 2 HF)|exact (field_bound G _ _ (slot Apply) [r;n;f;u;v] 1 HF)|exact (field_bound G _ _ (slot Apply) [r;n;f;u;v] 0 HF)]. }
  pose proof (assigned 5 G (worker_bound P) _ a HB HP) as H;rewrite apply_case_subst,parameters_assign,assign_up in H.
  apply (imp_elim _ _ _ H),eq_reflexivity.
Defined.
Definition substitute_result_equal G P r m n t u v r' m' n' t' u' v'
  (Hr:derives G (Eq r r')) (Hm:derives G (Eq m m')) (Hn:derives G (Eq n n')) (Ht:derives G (Eq t t')) (Hu:derives G (Eq u u')) (Hv:derives G (Eq v v'))
  (HP:derives G (substitute_result P r m n t u v)) : derives G (substitute_result P r' m' n' t' u' v').
Proof.
  pose proof (eq_subst G r r' (substitute_result (rename_parameters Datatypes.S P) (Var 0) (shift_term m) (shift_term n) (shift_term t) (shift_term u) (shift_term v))) as H0.
  unfold inst in H0;rewrite !substitute_result_subst,!parameters_inst in H0;cbn [subst_term replace_zero] in H0;rewrite !instantiate_shift_term in H0.
  pose proof (H0 Hr HP) as D0.
  pose proof (eq_subst G m m' (substitute_result (rename_parameters Datatypes.S P) (shift_term r') (Var 0) (shift_term n) (shift_term t) (shift_term u) (shift_term v))) as H1.
  unfold inst in H1;rewrite !substitute_result_subst,!parameters_inst in H1;cbn [subst_term replace_zero] in H1;rewrite !instantiate_shift_term in H1.
  pose proof (H1 Hm D0) as D1.
  pose proof (eq_subst G n n' (substitute_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term m') (Var 0) (shift_term t) (shift_term u) (shift_term v))) as H2.
  unfold inst in H2;rewrite !substitute_result_subst,!parameters_inst in H2;cbn [subst_term replace_zero] in H2;rewrite !instantiate_shift_term in H2.
  pose proof (H2 Hn D1) as D2.
  pose proof (eq_subst G t t' (substitute_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term m') (shift_term n') (Var 0) (shift_term u) (shift_term v))) as H3.
  unfold inst in H3;rewrite !substitute_result_subst,!parameters_inst in H3;cbn [subst_term replace_zero] in H3;rewrite !instantiate_shift_term in H3.
  pose proof (H3 Ht D2) as D3.
  pose proof (eq_subst G u u' (substitute_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term m') (shift_term n') (shift_term t') (Var 0) (shift_term v))) as H4.
  unfold inst in H4;rewrite !substitute_result_subst,!parameters_inst in H4;cbn [subst_term replace_zero] in H4;rewrite !instantiate_shift_term in H4.
  pose proof (H4 Hu D3) as D4.
  pose proof (eq_subst G v v' (substitute_result (rename_parameters Datatypes.S P) (shift_term r') (shift_term m') (shift_term n') (shift_term t') (shift_term u') (Var 0))) as H5.
  unfold inst in H5;rewrite !substitute_result_subst,!parameters_inst in H5;cbn [subst_term replace_zero] in H5;rewrite !instantiate_shift_term in H5.
  pose proof (H5 Hv D4) as D5.
  exact D5.
Defined.
Definition substitute_at_intro G P r m n t u v (H:derives G (substitute_result P r m n t u v)) : derives G (substitute_at P (query SubstituteForm [r;m;n;t;u;v])).
Proof.
  pose proof (push 6 (worker_bound P) G _ H) as HH;unfold raise in HH;rewrite substitute_result_rename in HH.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as HE end.
  unfold up,query in HE;rewrite invoke_rename in HE.
  eapply substitute_result_equal;[exact (argument _ _ _ _ _ 0 HE)|exact (argument _ _ _ _ _ 1 HE)|exact (argument _ _ _ _ _ 2 HE)|exact (argument _ _ _ _ _ 3 HE)|exact (argument _ _ _ _ _ 4 HE)|exact (argument _ _ _ _ _ 5 HE)|apply under;exact HH].
Defined.
Definition substitute_other G P op xs (HO:opcode_number op<>opcode_number (slot SubstituteForm)) : derives G (substitute_at P (invoke op xs)).
Proof. unfold substitute_at,substitute_case,up;rewrite invoke_rename;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
  eapply different_calls;[exact HO|apply here]. Defined.
Definition substitute_extract G P Q r m n t u v (HP:derives G (substitute_at P (query SubstituteForm [r;m;n;t;u;v])))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;v])) : derives G (substitute_result P r m n t u v).
Proof.
  pose (a:=fun i=>match i with 0=>v|1=>u|2=>t|3=>n|4=>m|_=>r end).
  assert (HB:forall i,i<6->derives G (Le (a i) (worker_bound P))).
  { intros [|[|[|[|[|[|i]]]]]] Hi;try lia;unfold a;apply reflects;
    [exact (field_bound G _ _ (slot SubstituteForm) [r;m;n;t;u;v] 5 HF)|exact (field_bound G _ _ (slot SubstituteForm) [r;m;n;t;u;v] 4 HF)|exact (field_bound G _ _ (slot SubstituteForm) [r;m;n;t;u;v] 3 HF)|exact (field_bound G _ _ (slot SubstituteForm) [r;m;n;t;u;v] 2 HF)|exact (field_bound G _ _ (slot SubstituteForm) [r;m;n;t;u;v] 1 HF)|exact (field_bound G _ _ (slot SubstituteForm) [r;m;n;t;u;v] 0 HF)]. }
  pose proof (assigned 6 G (worker_bound P) _ a HB HP) as H;rewrite substitute_case_subst,parameters_assign,assign_up in H.
  apply (imp_elim _ _ _ H),eq_reflexivity.
Defined.
Definition replace_use G P r n E t v w
  (HI:derives G (replace_result P r n E t v))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;w])) : derives G (Eq v w).
Proof.
  pose proof (all_elim G _ w HI) as H;unfold inst in H;cbn [subst_formula subst_term] in H;rewrite ArithmeticCheckerFacts.fact_subst in H;cbn [map subst_term replace_zero] in H;rewrite !instantiate_shift_term in H.
  eapply imp_elim;[eapply imp_elim;[exact H|]|exact HF].
  apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;w] 4 HF).
Defined.
Definition replace_induction G P Q r n E t v (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v])) : derives G (replace_result P r n E t v).
Proof.
  pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
  eapply replace_extract;[eapply and_left;exact HP|exact HF].
Defined.
Definition replace_intro G P r n E t v (H:derives G (replace_result P r n E t v)) : derives G (inst (query Replace [r;n;E;t;v]) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply replace_at_intro;exact H|apply and_intro;[apply apply_other;discriminate|apply substitute_other;discriminate]]. Defined.
Definition apply_use G P r n f u v w
  (HI:derives G (apply_result P r n f u v))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;w])) : derives G (Eq v w).
Proof.
  pose proof (all_elim G _ w HI) as H;unfold inst in H;cbn [subst_formula subst_term] in H;rewrite ArithmeticCheckerFacts.fact_subst in H;cbn [map subst_term replace_zero] in H;rewrite !instantiate_shift_term in H.
  eapply imp_elim;[eapply imp_elim;[exact H|]|exact HF].
  apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;w] 4 HF).
Defined.
Definition apply_induction G P Q r n f u v (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v])) : derives G (apply_result P r n f u v).
Proof.
  pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
  eapply apply_extract;[eapply and_left;eapply and_right;exact HP|exact HF].
Defined.
Definition apply_intro G P r n f u v (H:derives G (apply_result P r n f u v)) : derives G (inst (query Apply [r;n;f;u;v]) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply replace_other;discriminate|apply and_intro;[apply apply_at_intro;exact H|apply substitute_other;discriminate]]. Defined.
Definition substitute_use G P r m n t u v w
  (HI:derives G (substitute_result P r m n t u v))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;w])) : derives G (Eq v w).
Proof.
  pose proof (all_elim G _ w HI) as H;unfold inst in H;cbn [subst_formula subst_term] in H;rewrite ArithmeticCheckerFacts.fact_subst in H;cbn [map subst_term replace_zero] in H;rewrite !instantiate_shift_term in H.
  eapply imp_elim;[eapply imp_elim;[exact H|]|exact HF].
  apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;w] 5 HF).
Defined.
Definition substitute_induction G P Q r m n t u v (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;v])) : derives G (substitute_result P r m n t u v).
Proof.
  pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
  eapply substitute_extract;[eapply and_right;eapply and_right;exact HP|exact HF].
Defined.
Definition substitute_intro G P r m n t u v (H:derives G (substitute_result P r m n t u v)) : derives G (inst (query SubstituteForm [r;m;n;t;u;v]) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply replace_other;discriminate|apply and_intro;[apply apply_other;discriminate|apply substitute_at_intro;exact H]]. Defined.
Definition other_intro G P op xs (HR:opcode_number op<>opcode_number (slot Replace))
  (HA:opcode_number op<>opcode_number (slot Apply)) (HS:opcode_number op<>opcode_number (slot SubstituteForm)) :
  derives G (inst (invoke op xs) (property P)).
Proof. rewrite property_inst;apply and_intro;[apply replace_other;exact HR|apply and_intro;[apply apply_other;exact HA|apply substitute_other;exact HS]]. Defined.
Definition property_equal G P x y (HE:derives G (Eq x y)) (HP:derives G (inst x (property P))) : derives G (inst y (property P)).
Proof. exact (eq_subst G x y (property P) HE HP). Defined.
End ArithmeticHereditaryFunctionInvariant.
Print Assumptions ArithmeticHereditaryFunctionInvariant.replace_induction.
Print Assumptions ArithmeticHereditaryFunctionInvariant.apply_induction.
Print Assumptions ArithmeticHereditaryFunctionInvariant.substitute_induction.
