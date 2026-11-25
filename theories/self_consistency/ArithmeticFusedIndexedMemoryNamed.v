(** Identify both outputs of a strict evaluator before using its local typing support. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedMemoryResult ArithmeticEquality ArithmeticFusedMemoryApplication ArithmeticTypingOffsetParameters ArithmeticFusedFutureGuardedFrame ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureComputedEntry
 ArithmeticFusedInsertionPaths ArithmeticFusedResidualObservation ArithmeticFusedResidualVariable
 ArithmeticFusedResidualResult ArithmeticFusedIndexedMemoryResult.
Module ArithmeticFusedIndexedMemoryNamed.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module M:=ArithmeticFusedIndexedMemoryResult.ArithmeticFusedIndexedMemoryResult.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation K L:=(ArithmeticWorkerConstructionSetup.source (E.construction L)).
Local Abbreviation row L t u:=(ArithmeticTypedEnvironmentSyntax.replaced (K L) (Succ Zero) (E.depth L) (E.env L) t u).
Local Abbreviation MR:=ArithmeticFusedIndexedMemoryResult.point.
Local Lemma local_inst L t:ArithmeticFusedIndexedMemoryResult.E.sub (replace_zero t)
   (ArithmeticFusedIndexedMemoryResult.E.ren Datatypes.S L)=L.
Proof.
 unfold ArithmeticFusedIndexedMemoryResult.E.sub,ArithmeticFusedIndexedMemoryResult.E.ren;rewrite ArithmeticFusedIndexedMemoryResult.E.action_compose.
 rewrite <-(ArithmeticFusedIndexedMemoryResult.E.identity L) at 2.
 apply ArithmeticFusedIndexedMemoryResult.E.action_ext;intro x;apply ArithmeticEquality.instantiate_shift_term.
Qed.
Definition reclassify G O P tick L Q seed g t T u V W
 (h:derives G (MR O P tick L Q seed g t T u V)) (eq:derives G (Eq V W)):
 derives G (MR O P tick L Q seed g t T u W).
Proof.
 pose proof (eq_subst G V W (MR (rename_parameters Datatypes.S O) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
   (shift_term tick) (ArithmeticFusedIndexedMemoryResult.E.ren Datatypes.S L) (ArithmeticFusedIndexedMemoryResult.W.ren Datatypes.S Q)
   (shift_term seed) (shift_term g) (shift_term t) (shift_term T) (shift_term u) (Var 0))) as mv.
 unfold inst in mv;rewrite !ArithmeticFusedIndexedMemoryResult.point_sub,!parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,
   !local_inst,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!ArithmeticEquality.instantiate_shift_term in mv.
 exact (mv eq h).
Defined.
Definition subject G O P tick L Q seed g t T u V y
 (h:derives G (MR O P tick L Q seed g t T u V)) (eq:derives G (Eq u y)):
 derives G (MR O P tick L Q seed g t T y V).
Proof.
 pose proof (eq_subst G u y (MR (rename_parameters Datatypes.S O) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
   (shift_term tick) (ArithmeticFusedIndexedMemoryResult.E.ren Datatypes.S L) (ArithmeticFusedIndexedMemoryResult.W.ren Datatypes.S Q)
   (shift_term seed) (shift_term g) (shift_term t) (shift_term T) (Var 0) (shift_term V))) as mv.
 unfold inst in mv;rewrite !ArithmeticFusedIndexedMemoryResult.point_sub,!parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,
   !local_inst,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!ArithmeticEquality.instantiate_shift_term in mv.
 exact (mv eq h).
Defined.

Definition point G orig P tick L W seed g t A x B u V (model:derives G (conditions (K L)))
 (subj:derives G (row L t u)) (class:derives G (row L A V))
 (from_row:derives G (M.point orig P tick L W seed g t A x B)):
 derives G (M.point orig P tick L W seed g t A u V).
Proof.
 pose proof (ArithmeticFusedBinderAssembly.functional G (K L) model) as functional.
 pose proof (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ from_row)))) as anchored.
 eapply reclassify.
 - eapply subject;[exact from_row|].
   exact (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) t x u functional (and_left _ _ _ (and_left _ _ _ anchored)) subj).
 - exact (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) A B V functional (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ anchored))) class).
Defined.
Definition named G orig P tick L W bound seed g t A u V (model:derives G (conditions (K L)))
 (subj:derives G (row L t u)) (class:derives G (row L A V))
 (result:derives G (M.result orig P tick L W bound seed g t A)):
 derives G (M.point orig P tick L W seed g t A u V).
Proof.
 pose proof (push 2 bound G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 bound G _ subj) as ss;unfold raise in ss;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in ss.
 pose proof (push 2 bound G _ class) as aa;unfold raise in aa;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in aa.
 eapply M.eliminate;[|exact result]. unfold raise;rewrite M.point_ren.
 eapply point;[apply under;exact mm|apply under;exact ss|apply under;exact aa|apply here].
Defined.
End ArithmeticFusedIndexedMemoryNamed.
Print Assumptions ArithmeticFusedIndexedMemoryNamed.named.
