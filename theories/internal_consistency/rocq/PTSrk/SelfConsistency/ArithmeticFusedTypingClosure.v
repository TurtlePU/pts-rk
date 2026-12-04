(** Reduce the actual normalized least-table induction to the three
    structural typing clauses. The two typing leaves and all other entries
    of the forty-clause program are discharged in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticDiscreteOrder ArithmeticClauseAssignments ArithmeticUniversalBlocks ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallArguments ArithmeticCallBounds
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticPositiveSyntax
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction
 ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeInstanceSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedWorkerRow ArithmeticFusedWorkerLeaves ArithmeticFusedTypingInvariant
 ArithmeticRelativeHornConstruction ArithmeticHornProofs ArithmeticMembershipInterpretation.
Module ArithmeticFusedTypingClosure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedTypingInvariant.ArithmeticFusedTypingInvariant.

Definition critical:=[typing_product;typing_lambda;typing_application].
Definition prefix:=firstn 28 program.
Definition suffix:=skipn 31 program.
Definition simple:=prefix++suffix.
Lemma layout : program=prefix++critical++suffix. Proof. reflexivity. Qed.
Definition relation code P:=ArithmeticRelativeHornSyntax.operator code
 (shift_term (normal_bound P)) (shift_term (syntax_table P)) (shift_term (Succ (syntax_bound P))).
Lemma relation_rename code P f : ArithmeticPositiveSyntax.rename (lift_rename f) (relation code P)=relation code (rename_parameters f P).
Proof. unfold relation;rewrite ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition gate P N J B r:=ArithmeticFiniteTableInduction.table_closed (relation critical P)
 (ArithmeticRememberedInvariant.remember (normal_table P) (property P N J B r)) (Succ (normal_bound P)).

Definition append_left p : forall q G V R m T n x,derives G (program_at p V R m T n x)->
 derives G (program_at (p++q) V R m T n x).
Proof.
 induction p as [|a p IH];intros q G V R m T n x H;[apply false_elim;exact H|].
 eapply or_elim;[exact H|apply or_left,here|apply or_right,IH,here].
Defined.
Definition append_right p : forall q G V R m T n x,derives G (program_at q V R m T n x)->
 derives G (program_at (p++q) V R m T n x).
Proof. induction p;intros;[assumption|apply or_right,IHp;assumption]. Defined.
Definition split_program p : forall q G V R m T n x,derives G (program_at (p++q) V R m T n x)->
 derives G (Or (program_at p V R m T n x) (program_at q V R m T n x)).
Proof.
 induction p as [|a p IH];intros q G V R m T n x H;[apply or_right;exact H|].
 eapply or_elim;[exact H|apply or_left,or_left,here|].
 eapply or_elim;[eapply IH;apply here|apply or_left,or_right,here|apply or_right,here].
Defined.
Definition divide G V R m T n x (H:derives G (program_at program V R m T n x)) :
 derives G (Or (program_at simple V R m T n x) (program_at critical V R m T n x)).
Proof.
 rewrite layout in H;eapply or_elim;[exact (split_program prefix (critical++suffix) G V R m T n x H)|apply or_left,append_left,here|].
 eapply or_elim;[eapply (split_program critical suffix);apply here|apply or_right,here|apply or_left,append_right,here].
Defined.

Definition other_branch G P N J B r Q x c op xs (EH:ArithmeticHornProofs.head (body c)=invoke op xs)
 (HT:opcode_number op<>opcode_number (slot Typing)) :
 branch c G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x (inst x (property P N J B r)).
Proof.
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|].
 rewrite property_inst,EH;apply other;assumption.
Defined.
Definition sort_branch G P N J B r Q x (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B)) :
 branch typing_sort G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x (inst x (property P N J B r)).
Proof.
 pose proof (push 4 (normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite setup_rename in PM.
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst.
 eapply (ArithmeticFusedTypingInvariant.sort _ (up_parameters 4 P) (up_parameters 4 N) _ _ _ _ _ _ (Var 3)).
 - apply under;exact PM.
 - exact (external_premise _ typing_sort (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x 0
      Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition variable_branch G P N J B r Q x (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B)) :
 branch typing_variable G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x (inst x (property P N J B r)).
Proof.
 pose proof (push 5 (normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite setup_rename in PM.
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst.
 eapply (ArithmeticFusedTypingInvariant.variable _ (up_parameters 5 P) (up_parameters 5 N) _ _ _ _ _ _ (Var 3)).
 - apply under;exact PM.
 - exact (external_premise _ typing_variable (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x 0
      Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)).
 - exact (external_premise _ typing_variable (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x 1
      Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)).
 - eapply and_left;exact (tests _ typing_variable (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x (here _ _)).
Defined.
Definition simple_branches G P N J B r Q x (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B)) :
 branches simple G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x (inst x (property P N J B r)).
Proof.
 unfold simple,prefix,suffix,program,all_operations,selected;cbn [map concat List.app firstn skipn].
 repeat (split;[first [eapply other_branch;[reflexivity|discriminate]|exact (sort_branch G P N J B r Q x HM)|
 exact (variable_branch G P N J B r Q x HM)]|]);exact tt.
Defined.

Definition from_critical G P N J B r Q x (HR:derives G (candidate P N J B r Q))
 (CC:derives G (ArithmeticPositiveClosureSyntax.closed (relation critical P) Q (Succ (normal_bound P))))
 (HB:derives G (Le (Succ x) (Succ (normal_bound P))))
 (HF:derives G (program_at critical (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (normal_bound P)) x)) :
 derives G (inst x (property P N J B r)).
Proof.
 pose proof (ArithmeticPositiveClosureSyntax.use_closed G _ _ _ x CC HB) as K.
 rewrite <-ArithmeticHornClosureLaws.instance_formula in K.
 pose proof (ArithmeticRememberedInvariant.extract G _ Q _ x HR HB (imp_elim _ _ _ K HF)) as H.
 rewrite ArithmeticRememberedInvariant.remember_inst in H;exact (and_right _ _ _ H).
Defined.
Definition candidate_closed G P N J B r Q (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B))
 (HR:derives G (candidate P N J B r Q))
 (CC:derives G (ArithmeticPositiveClosureSyntax.closed (relation critical P) Q (Succ (normal_bound P)))) :
 derives G (ArithmeticPositiveClosureSyntax.closed (relation program P) Q (Succ (normal_bound P))).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite setup_rename in PM.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite candidate_rename in PR.
 pose proof (renaming _ _ Datatypes.S CC) as PC;rewrite ArithmeticPositiveClosureSyntax.closed_rename,relation_rename in PC.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply (ArithmeticRememberedClosure.install _ (relation program (rename_parameters Datatypes.S P))
  (shift_term (normal_table P)) (property (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
  (shift_term J) (shift_term B) (shift_term r)) (shift_term Q) (Succ (shift_term (normal_bound P))) (Var 0)).
 - apply ArithmeticFiniteLeastRelation.least_closed;apply (normal_model _ (rename_parameters Datatypes.S P));eapply and_left;relax PM.
 - relax PR.
 - apply under,here.
 - rewrite <-ArithmeticHornClosureLaws.instance_formula.
   match goal with |-derives ?C _=>change (derives C (program_at program (shift_term (normal_bound P)) (shift_term (syntax_table P))
     (Succ (shift_term (syntax_bound P))) (shift_term Q) (Succ (shift_term (normal_bound P))) (Var 0))) end.
   rewrite program_self;apply here.
 - eapply or_elim;[eapply divide;rewrite program_self;apply here| |].
   + eapply ArithmeticRelativeHornCases.run;[eapply simple_branches;relax PM|apply here].
   + eapply from_critical;[relax PR|relax PC|apply under,under,here|apply here].
Defined.
Definition table_preservation G P N J B r (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B))
 (HG:derives G (gate P N J B r)) : derives G (ArithmeticFiniteTableInduction.table_closed
 (relation program P) (ArithmeticRememberedInvariant.remember (normal_table P) (property P N J B r)) (Succ (normal_bound P))).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite setup_rename in PM.
 pose proof (fresh_all G _ HG) as PG.
 apply all_intro,imp_intro,imp_intro.
 unfold ArithmeticPositiveActions.insert;rewrite relation_rename.
 eapply (candidate_closed _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
  (shift_term J) (shift_term B) (shift_term r));[relax PM| |].
 - unfold candidate.
   match goal with |-derives (?F :: ?K) ?Z=>replace F with Z;[apply here|] end.
   unfold ArithmeticInductionSyntax.insert;rewrite ArithmeticRememberedInvariant.remember_rename,property_rename;reflexivity.
 - unfold gate,ArithmeticFiniteTableInduction.table_closed in PG.
   unfold ArithmeticPositiveActions.insert in PG;rewrite relation_rename in PG.
   eapply imp_elim;[eapply imp_elim;[relax PG|apply under,here]|apply here].
Defined.
Definition all_properties G P N J B r (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B))
 (HG:derives G (gate P N J B r)) : derives G (ArithmeticFiniteRelationInduction.invariant
 (ArithmeticRememberedInvariant.remember (normal_table P) (property P N J B r)) (normal_table P) (Succ (normal_bound P))).
Proof.
 eapply ArithmeticFiniteTableInduction.induction;
 [apply ArithmeticRememberedInvariant.remember_bounded,at_bounded|
  apply (normal_model _ P);eapply and_left;exact HM|exact (table_preservation G P N J B r HM HG)].
Defined.
Definition typed_spec G P N J B r k C t A
 (HP:derives G (ArithmeticFiniteRelationInduction.invariant (ArithmeticRememberedInvariant.remember (normal_table P) (property P N J B r))
 (normal_table P) (Succ (normal_bound P))))
 (HF:derives G (ArithmeticTypedEnvironmentSyntax.typing P k C t A)) : derives G (spec P N J B r k C t A).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ _ (query Typing [k;C;t;A]) HP (and_left _ _ _ HF)) as H.
 change (derives G (Imp (inst (query Typing [k;C;t;A]) (ArithmeticMembershipInterpretation.membership (normal_table P)))
 (inst (query Typing [k;C;t;A]) (ArithmeticRememberedInvariant.remember (normal_table P) (property P N J B r))))) in H.
 rewrite ArithmeticMembershipInterpretation.membership_inst,ArithmeticRememberedInvariant.remember_inst,property_inst in H.
 pose proof (and_right _ _ _ (imp_elim _ _ _ H (and_right _ _ _ HF))) as HA.
 pose (f:=fun z=>match z with 0=>A|1=>t|2=>C|_=>k end).
 assert (HB:forall z,z<4->derives G (Le (f z) (normal_bound P))).
 { intros [|[|[|[|z]]]] Hz;try lia;apply ArithmeticDiscreteOrder.reflects;first
  [exact (field_bound G _ _ (slot Typing) [k;C;t;A] 3 HF)|exact (field_bound G _ _ (slot Typing) [k;C;t;A] 2 HF)|
   exact (field_bound G _ _ (slot Typing) [k;C;t;A] 1 HF)|exact (field_bound G _ _ (slot Typing) [k;C;t;A] 0 HF)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (normal_bound P) _ f HB HA) as K.
 rewrite code_case_subst,!parameters_assign,!assign_up in K;apply (imp_elim _ _ _ K),eq_reflexivity.
Defined.

Lemma gate_rename P N J B r f : rename_formula f (gate P N J B r)=gate (rename_parameters f P) (rename_parameters f N)
 (rename_term f J) (rename_term f B) (rename_term f r).
Proof. unfold gate;rewrite ArithmeticFiniteTableInduction.table_closed_rename,relation_rename,
 ArithmeticRememberedInvariant.remember_rename,property_rename;reflexivity. Qed.
Lemma gate_bounded P N J B r : bounded (gate P N J B r).
Proof. unfold gate,ArithmeticFiniteTableInduction.table_closed;apply bounded_all,bounded_imp.
 - apply realizes_bounded;unfold ArithmeticInductionSyntax.insert;rewrite ArithmeticRememberedInvariant.remember_rename,property_rename;apply ArithmeticRememberedInvariant.remember_bounded,at_bounded.
 - apply ArithmeticPositiveClosureSyntax.closed_bounded,ArithmeticPositiveSyntax.rename_bounded_expression,operator_bounded.
Qed.

Definition apply_spec G P N J B r k C t A n D E L
 (H:derives G (spec P N J B r k C t A))
 (HB:forall i,i<4->derives G (Le (nth i [n;D;E;L] Zero) (ArithmeticFusedWorkerRow.radius P N J))) :
 derives G (ArithmeticFusedWorkerRow.point P N J B r k C n D E t A L).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (ArithmeticFusedWorkerRow.radius P N J) _
  (fun i=>nth i [n;D;E;L] Zero) HB H) as K.
 rewrite ArithmeticFusedWorkerRow.point_subst,!parameters_assign,!assign_up in K;exact K.
Defined.

Definition row G P N J B r (HM:derives G (ArithmeticFusedWorkerLeaves.setup P N J B))
 (HG:derives G (gate P N J B r)) : derives G (ArithmeticFusedWorkerRow.row P N J B r).
Proof.
 pose (row_limit:=ArithmeticFusedWorkerRow.radius P N J).
 pose proof (push 8 row_limit G _ HM) as PM;unfold raise in PM;rewrite setup_rename in PM.
 pose proof (push 8 row_limit G _ HG) as PG;unfold raise in PG;rewrite gate_rename in PG.
 apply ArithmeticBoundedQuantifierBlocks.introduce.
 unfold ArithmeticFusedWorkerRow.point;apply imp_intro,imp_intro,imp_intro.
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[|apply under,under,here]|apply under,here]|apply here].
 eapply (apply_spec _ (up_parameters 8 P) (up_parameters 8 N) (up 8 J) (up 8 B) (up 8 r)
   (Var 0) (Var 1) (Var 5) (Var 6) (Var 2) (Var 3) (Var 4) (Var 7)).
 - eapply typed_spec;[eapply all_properties;[relax PM|relax PG]|apply here].
 - intros [|[|[|[|i]]]] Hi;try lia;do 3 apply under;first
   [exact (ArithmeticClauseAssignments.variable_bound 8 row_limit G 2 ltac:(lia))|
    exact (ArithmeticClauseAssignments.variable_bound 8 row_limit G 3 ltac:(lia))|
    exact (ArithmeticClauseAssignments.variable_bound 8 row_limit G 4 ltac:(lia))|
    exact (ArithmeticClauseAssignments.variable_bound 8 row_limit G 7 ltac:(lia))].
Defined.
End ArithmeticFusedTypingClosure.
Print Assumptions ArithmeticFusedTypingClosure.simple_branches.
Print Assumptions ArithmeticFusedTypingClosure.gate_bounded.
Print Assumptions ArithmeticFusedTypingClosure.row.
