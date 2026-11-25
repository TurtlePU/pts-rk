(** A genuine single substitution answers lookups made by an independently
    chosen source classifier. The typed insertion constructs its small
    extended context and the actual lift model already pays for lookup
    completion there. Its two stored images and classifier origins persist. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticCallBounds ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticContextLookupModelSyntax ArithmeticContextLookupRecovery ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedLiftSetup ArithmeticTypingShiftSetup ArithmeticTypedClassShift ArithmeticTypedInsertion ArithmeticTypedSingleFrame ArithmeticTypedSingleSetup ArithmeticFusedSingleFields
 ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentInitial ArithmeticArgumentPruning.
Module ArithmeticFusedFutureSingleSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module T:=ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Module X:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Module H:=ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Module F:=ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Module S:=ArithmeticSupportedEnvironmentSyntax.ArithmeticSupportedEnvironmentSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation ctx B R k C:=(fact R (Succ B) Context [k;C]).
Local Abbreviation ext n D:=(binary GExtend n D).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition room O J B R k C:=And (conditions O) (And (conditions J) (And (model B R (Succ B)) (And (ctx B R k C)
 (Le (ArithmeticContextLookupModelSyntax.completion_limit B) (syntax_bound O))))).
Lemma room_ren O J B R k C f:rename_formula f (room O J B R k C)=room (rename_parameters f O) (rename_parameters f J) (rn f B) (rn f R) (rn f k) (rn f C).
Proof. unfold room;cbn [rename_formula];rewrite !conditions_rename,model_rename,fact_rename,ArithmeticContextLookupModelSyntax.completion_limit_rename;reflexivity. Qed.
Definition recover G O J B R k C i A (H0:derives G (room O J B R k C)) (ix:derives G (Le (Succ i) k)) (lk:derives G (lookup J C i A)):derives G (lookup O C i A).
Proof.
 pose proof (original_model _ O ltac:(field H0)) as mo;pose proof (original_model _ J ltac:(field H0)) as mj.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (syntax_bound J) (syntax_bound O))| |].
 - eapply ArithmeticModelCarrier.original_fact;[apply here|apply under;exact mj|apply under;exact mo|apply under;exact lk].
 - eapply (ArithmeticContextLookupRecovery.recover _ B R (syntax_bound O) (syntax_table O) (syntax_bound J) (syntax_table J) k);[apply under;field H0|apply under;exact mo|apply under;exact mj|
 apply under;field H0|apply ArithmeticCallBounds.forget_successor,here|apply under;field H0|apply under;exact ix|apply under;exact lk].
Defined.
Section Mode.
Variable retained:bool.
Definition select_for G O J B R P Q N L r m C0 n D d k C l V Z (H0:derives G (room O J B R k C))
 (E:derives G ((S.environment_for retained) O P Q N L r m C0 n D d k C l V Z)):derives G ((S.environment_for retained) J P Q N L r m C0 n D d k C l V Z).
Proof. apply and_intro;[field E|apply and_intro;[field E|]]. pose (b:=syntax_bound J).
 pose proof (push 2 b G _ H0) as HH;unfold raise in HH;rewrite room_ren in HH. pose proof (push 2 b G _ E) as EE;unfold raise in EE;rewrite (S.environment_rename_for retained) in EE.
 apply introduce,imp_intro,imp_intro;eapply ((S.use_entries_for retained) _ (up_parameters 2 O));[apply under,under;field EE|apply under,here|eapply recover;[apply under,under;exact HH|apply under,here|apply here]].
Defined.
Definition covering G H0 J n D A U (M0:derives G (T.conditions H0)) (MJ:derives G (conditions J)) (typed:derives G (typing (T.source H0) n D A U)):
 derives G (room (T.new_source H0) J (X.context_bound (T.source_transport H0)) (X.context_table (T.source_transport H0)) (Succ n) (ext D A)).
Proof. pose proof (T.models G H0 M0) as mm;pose proof (H.source_transport_model _ _ mm) as ms.
 pose proof (ArithmeticTypedClassShift.source_typing G (T.source H0) (T.source_transport H0) n D A U (H.source_model _ _ mm) ms (H.source_syntax_cover _ _ mm) (H.source_normal_cover _ _ mm) typed) as ty.
 unfold room;repeat first [exact (H.new_source_model _ _ mm)|exact MJ|exact (X.context_original _ _ ms)|exact (ArithmeticTypedInsertion.scope_extension _ _ _ _ _ _ ms ty)|
 exact (H.coverage_cover _ _ mm)|apply and_intro].
Defined.
Definition initialize_for G H0 J P Q B R r n D A u a av E (M0:derives G (T.conditions H0)) (MJ:derives G (conditions J))
 (typed:derives G (F.frame H0 r n D A u a av E)) (ctx0:derives G (ArithmeticFusedSingleFields.origin B R n D))
 (chosen:derives G (ArithmeticSupportedEnvironmentInitial.frame (T.new_source H0) (T.target H0) P Q)):
 derives G ((S.environment_for retained) J P Q (T.target H0) (ArithmeticFusedSingleFields.limit B n A u) r (Succ n) (ext D A) n D Zero (Succ n) (ext D A) n D (ext E u)).
Proof. eapply (select_for _ (T.new_source H0) J (X.context_bound (T.source_transport H0)) (X.context_table (T.source_transport H0)));
 [exact (covering _ H0 J n D A (unary TSort a) M0 MJ (and_left _ _ _ typed))|].
 eapply (ArithmeticSupportedEnvironmentInitial.initialize_for retained);[exact chosen|exact (ArithmeticFusedSingleFields.environment _ H0 B R r n D A u a av E M0 typed ctx0)].
Defined.
End Mode.
Definition select := select_for false.
Definition initialize := initialize_for false.
End ArithmeticFusedFutureSingleSource.
Print Assumptions ArithmeticFusedFutureSingleSource.initialize.
