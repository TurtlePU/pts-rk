(** Remember only the source of a functional environment image. A fresh
    variable needs no source certificate. The current classifier is recovered
    separately by uniqueness, so binder propagation needs only the actual
    subject shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftFresh ArithmeticTypedShiftLambda
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticOffsetSubstitutionSetup ArithmeticRetainedSourceOrigin.
Module ArithmeticRetainedLambdaMemory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation porigin:=ArithmeticRetainedSourceOrigin.entry.
Definition remembers O P m D d u:=Imp (lambda u) (porigin O P m D d u).
Lemma remembers_bounded O P m D d u:bounded (remembers O P m D d u).
Proof. apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticRetainedSourceOrigin.entry_bounded]. Qed.
Lemma remembers_ren O P m D d u f:rename_formula f (remembers O P m D d u)=
 remembers (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rn f m) (rn f D) (rn f d) (rn f u).
Proof. unfold remembers;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticRetainedSourceOrigin.entry_ren;reflexivity. Qed.
Lemma remembers_sub O P m D d u f:subst_formula f (remembers O P m D d u)=
 remembers (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (sb f m) (sb f D) (sb f d) (sb f u).
Proof. unfold remembers;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticRetainedSourceOrigin.entry_sub;reflexivity. Qed.
Definition value_equal G O P m D d u v (E:derives G (Eq u v))
 (H:derives G (remembers O P m D d u)):derives G (remembers O P m D d v).
Proof.
 pose proof (eq_subst G u v (remembers (rename_parameters Datatypes.S O)
  (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
  (shift_term m) (shift_term D) (shift_term d) (Var 0))) as move.
 unfold inst in move;rewrite !remembers_sub,!parameters_inst,
  !ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in move;exact (move E H).
Defined.
Definition variable G O P m D d a:derives G (remembers O P m D d (unary TVar a)).
Proof. apply imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedLiftFresh.variable_not_lambda|apply here]. Defined.
Definition shifted G O P m D d u v
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions P))))
 (HU:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero u v))
 (H:derives G (remembers O P m D d u)):
 derives G (remembers O P m D (Succ d) v).
Proof.
 apply imp_intro;eapply ArithmeticRetainedSourceOrigin.advance;
 [apply under;exact MP|apply under;exact HD| |apply under;exact HU].
 eapply imp_elim;[apply under;exact H|].
 eapply ArithmeticTypedShiftLambda.reflect;
 [apply under;exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _
   (ArithmeticTypingOffsetModels.substitution_conditions G P MP))|apply under;exact HU|apply here].
Defined.
Definition value O P N m D d Z i u:=And (ArithmeticTypedEnvironmentSyntax.get N Z i u) (remembers O P m D d u).
Definition witness O P N L m D d Z i:=exists_block 1 L
 (value (up_parameters 1 O) (ArithmeticTypingOffsetParameters.up_parameters 1 P)
 (up_parameters 1 N) (up 1 m) (up 1 D) (up 1 d) (up 1 Z) (up 1 i) (Var 0)).
Definition at_index S O P N L m D d k C Z i A:=Imp (Le (Succ i) k)
 (Imp (ArithmeticTypedEnvironmentSyntax.lookup S C i A) (witness O P N L m D d Z i)).
Definition entries S O P N L m D d k C Z:=alls 2 (syntax_bound S)
 (at_index (up_parameters 2 S) (up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
 (up_parameters 2 N) (up 2 L) (up 2 m) (up 2 D) (up 2 d) (up 2 k) (up 2 C) (up 2 Z) (Var 1) (Var 0)).
Lemma value_bounded O P N m D d Z i u:bounded (value O P N m D d Z i u).
Proof. apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.get_bounded|apply remembers_bounded]. Qed.
Lemma witness_bounded O P N L m D d Z i:bounded (witness O P N L m D d Z i).
Proof. apply exists_bounded,value_bounded. Qed.
Lemma entries_bounded S O P N L m D d k C Z:bounded (entries S O P N L m D d k C Z).
Proof. apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;
 [apply ArithmeticTypedEnvironmentSyntax.lookup_bounded|apply witness_bounded]]. Qed.
Lemma value_ren O P N m D d Z i u f:rename_formula f (value O P N m D d Z i u)=
 value (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f N)
 (rn f m) (rn f D) (rn f d) (rn f Z) (rn f i) (rn f u).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.get_rename,remembers_ren;reflexivity. Qed.
Lemma value_sub O P N m D d Z i u f:subst_formula f (value O P N m D d Z i u)=
 value (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P) (subst_parameters f N)
 (sb f m) (sb f D) (sb f d) (sb f Z) (sb f i) (sb f u).
Proof. unfold value;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.get_subst,remembers_sub;reflexivity. Qed.
Lemma witness_ren O P N L m D d Z i f:rename_formula f (witness O P N L m D d Z i)=
 witness (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f N)
 (rn f L) (rn f m) (rn f D) (rn f d) (rn f Z) (rn f i).
Proof. unfold witness;rewrite ArithmeticBoundedClauseSyntax.block_rename,value_ren,!up_parameters_rename,
 ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma witness_sub O P N L m D d Z i f:subst_formula f (witness O P N L m D d Z i)=
 witness (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P) (subst_parameters f N)
 (sb f L) (sb f m) (sb f D) (sb f d) (sb f Z) (sb f i).
Proof. unfold witness;rewrite ArithmeticGroundHornSyntax.block_subst,value_sub,!up_parameters_subst,
 ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_index_sub S O P N L m D d k C Z i A f:subst_formula f (at_index S O P N L m D d k C Z i A)=
 at_index (subst_parameters f S) (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (subst_parameters f N) (sb f L) (sb f m) (sb f D) (sb f d) (sb f k) (sb f C) (sb f Z) (sb f i) (sb f A).
Proof. unfold at_index;cbn [subst_formula subst_term];rewrite ArithmeticTypedEnvironmentSyntax.lookup_subst,witness_sub;reflexivity. Qed.
Lemma entries_ren S O P N L m D d k C Z f:rename_formula f (entries S O P N L m D d k C Z)=
 entries (rename_parameters f S) (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rename_parameters f N) (rn f L) (rn f m) (rn f D) (rn f d) (rn f k) (rn f C) (rn f Z).
Proof. unfold entries,at_index;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];
 rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename,witness_ren,!up_parameters_rename,
 ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition introduce G O P N L m D d Z i u (B:derives G (Le u L))
 (H:derives G (value O P N m D d Z i u)):derives G (witness O P N L m D d Z i).
Proof.
 unfold witness;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>u));[intros;exact B|].
 rewrite value_sub,!parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact H.
Defined.
Definition index_equal G O P N L m D d Z i j (E:derives G (Eq i j))
 (H:derives G (witness O P N L m D d Z i)):derives G (witness O P N L m D d Z j).
Proof.
 pose proof (eq_subst G i j (witness (rename_parameters Datatypes.S O)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term L) (shift_term m) (shift_term D) (shift_term d) (shift_term Z) (Var 0))) as move.
 unfold inst in move;rewrite !witness_sub,!parameters_inst,
 !ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in move;exact (move E H).
Defined.
Definition use_entries G S O P N L m D d k C Z i A (H:derives G (entries S O P N L m D d k C Z))
 (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup S C i A)):
 derives G (witness O P N L m D d Z i).
Proof.
 pose (a:=fun j=>match j with 0=>A|_=>i end).
 assert (HA:forall j,j<2->derives G (Le (a j) (syntax_bound S))).
 { intros [|[|j]] hj;try lia;unfold a;apply ArithmeticDiscreteOrder.reflects;
   [exact (ArithmeticCheckerFacts.field_bound G _ _ Lookup [C;i;A] 2 LK)|
    exact (ArithmeticCheckerFacts.field_bound G _ _ Lookup [C;i;A] 1 LK)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (syntax_bound S) _ a HA H) as use.
 rewrite at_index_sub,!parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in use.
 exact (imp_elim _ _ _ (imp_elim _ _ _ use BI) LK).
Defined.
End ArithmeticRetainedLambdaMemory.
Print Assumptions ArithmeticRetainedLambdaMemory.shifted.
Print Assumptions ArithmeticRetainedLambdaMemory.entries_bounded.
Print Assumptions ArithmeticRetainedLambdaMemory.use_entries.
