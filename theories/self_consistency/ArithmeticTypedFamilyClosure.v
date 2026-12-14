(** Shared original-table induction.  Concrete families supply their proved
    non-structural branches; only product, lambda and application closure
    remain in the explicit gate. *)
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
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedFamilyInvariant ArithmeticFusedTypingClosure ArithmeticArgumentPruning
 ArithmeticRelativeHornConstruction ArithmeticHornProofs ArithmeticMembershipInterpretation.
Module ArithmeticTypedFamilyClosure.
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
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Section Family.
Variable S:ArithmeticTypedFamilyInvariant.signature.
Local Abbreviation origin:=(ArithmeticTypedFamilyInvariant.schema_origin S).
Local Abbreviation spec:=(ArithmeticTypedFamilyInvariant.schema_spec S).
Local Abbreviation rename_family:=(ArithmeticTypedFamilyInvariant.rename_family S).
Local Abbreviation up_family:=(ArithmeticTypedFamilyInvariant.up_family S).
Local Abbreviation family_assign:=(ArithmeticTypedFamilyInvariant.family_assign S).
Local Abbreviation origin_ren:=(ArithmeticTypedFamilyInvariant.origin_ren S).
Local Abbreviation property:=(ArithmeticTypedFamilyInvariant.property S).
Local Abbreviation candidate:=(ArithmeticTypedFamilyInvariant.candidate S).
Local Abbreviation property_inst:=(ArithmeticTypedFamilyInvariant.property_inst S).
Local Abbreviation property_rename:=(ArithmeticTypedFamilyInvariant.property_rename S).
Local Abbreviation candidate_rename:=(ArithmeticTypedFamilyInvariant.candidate_rename S).
Local Abbreviation code_case_subst:=(ArithmeticTypedFamilyInvariant.code_case_subst S).
Local Abbreviation at_bounded:=(ArithmeticTypedFamilyInvariant.at_bounded S).
Local Abbreviation other:=(ArithmeticTypedFamilyInvariant.other S).
Definition actual F x:=And (Le (Succ x) (Succ (normal_bound (origin F)))) (member (normal_table (origin F)) x).
Lemma actual_rename F x f:rename_formula f (actual F x)=actual (rename_family f F) (rename_term f x).
Proof. unfold actual;cbn [rename_formula rename_term];rewrite member_rename,origin_ren;reflexivity. Qed.
Lemma actual_inst F x:inst x (actual (rename_family Datatypes.S F) (Var 0))=actual F x.
Proof. unfold actual,inst;rewrite origin_ren;cbn [subst_formula subst_term];rewrite member_subst;
 change (And (Le (Succ x) (Succ (subst_term (replace_zero x) (shift_term (normal_bound (origin F))))))
 (member (subst_term (replace_zero x) (shift_term (normal_table (origin F)))) x)=actual F x);
 rewrite !instantiate_shift_term;reflexivity. Qed.
Definition actual_equal G F x y (E:derives G (Eq x y)) (A:derives G (actual F x)):derives G (actual F y).
Proof. pose proof (eq_subst G x y (actual (rename_family Datatypes.S F) (Var 0))) as K;rewrite !actual_inst in K;exact (K E A). Defined.
Definition head G F T x c (A:derives G (actual F x)):
 derives (matrix c (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x::
 context (local_count (body c)) (normal_bound (origin F)) G)
 (actual (up_family (local_count (body c)) F) (ArithmeticHornProofs.head (body c))).
Proof. pose proof (push (local_count (body c)) (normal_bound (origin F)) G _ A) as H.
 unfold raise in H;rewrite actual_rename in H.
 eapply actual_equal;[apply symmetry;eapply and_left;apply here|apply under;exact H]. Defined.
Definition other_branch G F T x c op xs (EH:ArithmeticHornProofs.head (body c)=invoke op xs)
 (HT:opcode_number op<>opcode_number (slot Typing)) :
 branch c G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof. unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst,EH;apply other;assumption. Defined.
Record leaf_instance:=LeafInstance {
 leaf_ready:list formula->ArithmeticTypedFamilyInvariant.schema_family S->Type;
 leaf_rename:forall G F f,leaf_ready G F->leaf_ready (map (rename_formula f) G) (rename_family f F);
 leaf_weaken:forall G K F,incl G K->leaf_ready G F->leaf_ready K F;
 leaf_model:forall G F,leaf_ready G F->derives G (conditions (origin F));
 leaf_branches:forall G F T x,leaf_ready G F->derives G (actual F x)->
  branches ArithmeticFusedTypingClosure.simple G (normal_bound (origin F)) (syntax_table (origin F))
  (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)) }.
Section Closure.
Variable L:leaf_instance.
Local Abbreviation ready:=(leaf_ready L).
Local Abbreviation renamed:=(leaf_rename L).
Local Abbreviation simple_branches:=(leaf_branches L).
Local Ltac model H:=let M:=fresh "model" in pose proof (leaf_model L _ _ H) as M;relax M.
Local Ltac extend_ready H:=refine (leaf_weaken L _ _ _ _ H);intros X HX;cbn [map In] in *;tauto.
Definition gate F:=ArithmeticFiniteTableInduction.table_closed
 (ArithmeticFusedTypingClosure.relation ArithmeticFusedTypingClosure.critical (origin F))
 (ArithmeticRememberedInvariant.remember (normal_table (origin F)) (property F)) (Succ (normal_bound (origin F))).
Definition from_critical G F T x (HR:derives G (candidate F T))
 (CC:derives G (ArithmeticPositiveClosureSyntax.closed (ArithmeticFusedTypingClosure.relation ArithmeticFusedTypingClosure.critical (origin F)) T (Succ (normal_bound (origin F)))))
 (HB:derives G (Le (Succ x) (Succ (normal_bound (origin F)))))
 (HF:derives G (program_at ArithmeticFusedTypingClosure.critical (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x)) :
 derives G (inst x (property F)).
Proof. pose proof (ArithmeticPositiveClosureSyntax.use_closed G _ _ _ x CC HB) as H;rewrite <-ArithmeticHornClosureLaws.instance_formula in H.
 pose proof (ArithmeticRememberedInvariant.extract G _ T _ x HR HB (imp_elim _ _ _ H HF)) as K;
 rewrite ArithmeticRememberedInvariant.remember_inst in K;exact (and_right _ _ _ K). Defined.
Definition candidate_closed G F T (M:ready G F) (HR:derives G (candidate F T))
 (CC:derives G (ArithmeticPositiveClosureSyntax.closed (ArithmeticFusedTypingClosure.relation ArithmeticFusedTypingClosure.critical (origin F)) T (Succ (normal_bound (origin F))))) :
 derives G (ArithmeticPositiveClosureSyntax.closed (ArithmeticFusedTypingClosure.relation program (origin F)) T (Succ (normal_bound (origin F)))).
Proof.
 pose proof (renamed G F Datatypes.S M) as PM.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite candidate_rename in PR.
 pose proof (renaming _ _ Datatypes.S CC) as PC;rewrite ArithmeticPositiveClosureSyntax.closed_rename,ArithmeticFusedTypingClosure.relation_rename in PC.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 pose (O:=origin (rename_family Datatypes.S F)).
 match goal with |-derives ?K _=>assert (old:derives K (actual (rename_family Datatypes.S F) (Var 0))) end.
 { apply and_intro;[rewrite origin_ren;apply under,here|].
   eapply (ArithmeticRememberedClosure.original_head _ (ArithmeticFusedTypingClosure.relation program O) _ (property (rename_family Datatypes.S F)) (shift_term T)).
   - apply ArithmeticFiniteLeastRelation.least_closed;apply (normal_model _ O);model PM.
   - relax PR.
   - unfold O;rewrite origin_ren;apply under,here.
   - rewrite <-ArithmeticHornClosureLaws.instance_formula. match goal with |-derives ?K _=>change (derives K (program_at program (normal_bound O) (syntax_table O) (Succ (syntax_bound O))
      (shift_term T) (Succ (normal_bound O)) (Var 0))) end;rewrite program_self;unfold O;rewrite origin_ren;apply here. }
 eapply (ArithmeticRememberedClosure.install _ (ArithmeticFusedTypingClosure.relation program O)
 (normal_table O) (property (rename_family Datatypes.S F)) (shift_term T) (Succ (normal_bound O)) (Var 0)).
 - apply ArithmeticFiniteLeastRelation.least_closed;apply (normal_model _ O);model PM.
 - relax PR.
 - unfold O;rewrite origin_ren;apply under,here.
 - rewrite <-ArithmeticHornClosureLaws.instance_formula. match goal with |-derives ?K _=>change (derives K (program_at program (normal_bound O) (syntax_table O) (Succ (syntax_bound O))
      (shift_term T) (Succ (normal_bound O)) (Var 0))) end;rewrite program_self;unfold O;rewrite origin_ren;apply here.
 - eapply or_elim;[eapply (ArithmeticFusedTypingClosure.divide _ (normal_bound O) (syntax_table O)
    (Succ (syntax_bound O)) (shift_term T) (Succ (normal_bound O)) (Var 0));
    rewrite program_self;unfold O;rewrite origin_ren;apply here| |].
   + eapply ArithmeticRelativeHornCases.run;[eapply simple_branches;[extend_ready PM|apply under;exact old]|apply here].
   + eapply from_critical;[relax PR|rewrite origin_ren;relax PC|rewrite origin_ren;apply under,under,here|apply here].
Defined.
Definition preservation G F (M:ready G F) (C:derives G (gate F)):
 derives G (ArithmeticFiniteTableInduction.table_closed (ArithmeticFusedTypingClosure.relation program (origin F))
 (ArithmeticRememberedInvariant.remember (normal_table (origin F)) (property F)) (Succ (normal_bound (origin F)))).
Proof.
 pose proof (renamed G F Datatypes.S M) as PM.
 pose proof (fresh_all G _ C) as PC.
 apply all_intro,imp_intro,imp_intro.
 unfold ArithmeticPositiveActions.insert;rewrite ArithmeticFusedTypingClosure.relation_rename.
 match goal with |-derives ?K _=>change (derives K (ArithmeticPositiveClosureSyntax.closed
  (ArithmeticFusedTypingClosure.relation program (rename_parameters Datatypes.S (origin F)))
  (Var 0) (Succ (normal_bound (rename_parameters Datatypes.S (origin F)))))) end.
 rewrite <-origin_ren.
 eapply (candidate_closed _ (rename_family Datatypes.S F));[extend_ready PM| |].
 - unfold candidate.
   match goal with |-derives (?X::?K) ?Z=>replace X with Z;[apply here|] end.
   unfold ArithmeticInductionSyntax.insert;rewrite ArithmeticRememberedInvariant.remember_rename,property_rename,origin_ren;reflexivity.
 - unfold gate,ArithmeticFiniteTableInduction.table_closed in PC. unfold ArithmeticPositiveActions.insert in PC;rewrite ArithmeticFusedTypingClosure.relation_rename in PC.
   rewrite origin_ren;eapply imp_elim;[eapply imp_elim;[relax PC|apply under,here]|apply here].
Defined.
Definition typed_spec G F k C t A
 (HP:derives G (ArithmeticFiniteRelationInduction.invariant (ArithmeticRememberedInvariant.remember (normal_table (origin F)) (property F))
 (normal_table (origin F)) (Succ (normal_bound (origin F)))))
 (HF:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A)) : derives G (spec F k C t A).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ _ (query Typing [k;C;t;A]) HP (and_left _ _ _ HF)) as H.
 change (derives G (Imp (inst (query Typing [k;C;t;A]) (ArithmeticMembershipInterpretation.membership (normal_table (origin F))))
 (inst (query Typing [k;C;t;A]) (ArithmeticRememberedInvariant.remember (normal_table (origin F)) (property F))))) in H.
 rewrite ArithmeticMembershipInterpretation.membership_inst,ArithmeticRememberedInvariant.remember_inst,property_inst in H.
 pose proof (and_right _ _ _ (imp_elim _ _ _ H (and_right _ _ _ HF))) as HA.
 pose (f:=fun z=>match z with 0=>A|1=>t|2=>C|_=>k end).
 assert (HB:forall z,z<4->derives G (Le (f z) (normal_bound (origin F)))).
 { intros [|[|[|[|z]]]] Hz;try lia;apply ArithmeticDiscreteOrder.reflects;first
  [exact (field_bound G _ _ (slot Typing) [k;C;t;A] 3 HF)|exact (field_bound G _ _ (slot Typing) [k;C;t;A] 2 HF)|
   exact (field_bound G _ _ (slot Typing) [k;C;t;A] 1 HF)|exact (field_bound G _ _ (slot Typing) [k;C;t;A] 0 HF)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (normal_bound (origin F)) _ f HB HA) as K.
 rewrite code_case_subst,family_assign,!assign_up in K;apply (imp_elim _ _ _ K),eq_reflexivity.
Defined.


Definition at_typing G F k C t A (M:ready G F) (H:derives G (gate F))
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A)):derives G (spec F k C t A).
Proof.
 eapply typed_spec;[|exact T]. eapply (ArithmeticFiniteTableInduction.induction _ (ArithmeticFusedTypingClosure.relation program (origin F)));
 [apply ArithmeticRememberedInvariant.remember_bounded,at_bounded|exact (normal_model _ (origin F) (leaf_model L _ _ M))|exact (preservation G F M H)].
Defined.
End Closure.
End Family.
End ArithmeticTypedFamilyClosure.
Print Assumptions ArithmeticTypedFamilyClosure.at_typing.
