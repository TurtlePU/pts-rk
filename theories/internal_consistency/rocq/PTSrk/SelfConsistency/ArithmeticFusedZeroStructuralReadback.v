(** The literal product and lambda clauses bind a readback of the source
    annotation. Identify that readback only after the Normal premise for the
    parent has been opened in the actual terminal model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameInvariant ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroStructuralExecution
 ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticBinderPrefixes ArithmeticFusedBinderAssembly ArithmeticTypedLiftModelActions.
Module ArithmeticFusedZeroStructuralReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Definition output r p A:=match r with Abstraction=>binary TPi A (p 3)|_=>classifier r p end.
Definition declaration r F p A d:=match r with Application=>Eq A (p 2)|_=>ArithmeticFusedZeroTypedApplication.read (origin F) (p 0) (p 2) d A end.
Definition raw F r p A i:=match i with
 |ParentType=>typing (origin F) (p 0) (p 1) (subject r p) (output r p A)
 |ParentNormal=>Eq Zero Zero
 |RangeType=>typing (origin F) (Succ (p 0)) (binary GExtend (p 1) A) (p 3) (unary TSort (p 9))
 |RangeIH=>spec F (Succ (p 0)) (binary GExtend (p 1) A) (p 3) (unary TSort (p 9))
 |BodyType=>match r with Abstraction=>typing (origin F) (Succ (p 0)) (binary GExtend (p 1) A) (p 4) (p 3)|_=>input F r p i end
 |BodyIH=>match r with Abstraction=>spec F (Succ (p 0)) (binary GExtend (p 1) A) (p 4) (p 3)|_=>input F r p i end
 |_=>input F r p i end.
Lemma output_ren r p A f:rename_term f (output r p A)=output r (pmap f p) (rename_term f A).
Proof. destruct r;first [apply classifier_ren|apply ArithmeticBinaryConstructors.binary_rename|reflexivity]. Qed.
Lemma declaration_ren r F p A d f:rename_formula f (declaration r F p A d)=declaration r (rename_family f F) (pmap f p) (rename_term f A) (rename_term f d).
Proof. destruct r;try reflexivity;apply ArithmeticNormalizedFacts.fact_rename. Qed.
Lemma raw_ren F r p A i f:rename_formula f (raw F r p A i)=raw (rename_family f F) r (pmap f p) (rename_term f A) i.
Proof. destruct i;cbn [raw];try apply input_rename;try reflexivity;try destruct r;cbn [raw];
 repeat first [rewrite input_rename|rewrite typing_rename|rewrite spec_ren|rewrite subject_ren|rewrite output_ren|
 rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Definition annotation_equal G F r p A d (M:ready G F) (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (p 0) (subject r p)))
 (H:derives G (declaration r F p A d)):derives G (Eq A (p 2)).
Proof.
 destruct r;[apply symmetry|apply symmetry|exact H];eapply normal_read;[exact M| |exact H|exact M| |exact H].
 - exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.PiNode _ _ _ (M terminal_model) N).
 - exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.LamNode _ _ _ (M terminal_model) N).
Defined.
Definition aligned G F r p A (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (p 0) (subject r p)))
 (E:derives G (Eq A (p 2))) (H:forall i,derives G (raw F r p A i)):forall i,derives G (input F r p i).
Proof.
 pose proof (ArithmeticBinaryConstructors.binary_equal G GExtend (p 1) A (p 1) (p 2) (eq_reflexivity G _) E) as ctx.
 destruct i;try exact N;try first [exact (H DomainType)|exact (H DomainGrade)|exact (H RangeGrade)|exact (H DomainIH)|exact (H FormGrade)|
 exact (H FormMaximum)|exact (H FunctionType)|exact (H FunctionIH)|exact (H ArgumentIH)|exact (H ComputedIH)|exact (H ReadArgument)|
 exact (H RawSubstitution)|exact (H ReadComputed)|exact (H ComputedNormal)].
 - destruct r;[exact (H ParentType)| |exact (H ParentType)]. eapply ArithmeticFusedBinderAssembly.typed_classifier;
 [exact (ArithmeticBinaryConstructors.binary_equal _ TPi _ (p 3) _ (p 3) E (eq_reflexivity G _))|exact (H ParentType)].
 - exact (ArithmeticBinderPrefixes.second G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) _ _ _ [p 3;unary TSort (p 9)] ctx (H RangeType)).
 - eapply ArithmeticFusedZeroFrameInvariant.equal_C;[exact ctx|exact (H RangeIH)].
 - destruct r;[apply eq_reflexivity| |apply eq_reflexivity].
   exact (ArithmeticBinderPrefixes.second G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) _ _ _ [p 4;p 3] ctx (H BodyType)).
 - destruct r;[apply eq_reflexivity| |apply eq_reflexivity]. eapply ArithmeticFusedZeroFrameInvariant.equal_C;[exact ctx|exact (H BodyIH)].
Defined.
Lemma result_sub F k C t A n D E f:subst_formula f (result F k C t A n D E)=result (subst_family f F)
 (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold result;rewrite ArithmeticTypedReplacementSyntax.result_subst,width_sub;reflexivity. Qed.
Definition changed_classifier G F k C t A B n D E (H:derives G (Eq A B)) (R:derives G (result F k C t A n D E)):
 derives G (result F k C t B n D E).
Proof.
 pose proof (eq_subst G A B (result (rename_family Datatypes.S F) (shift_term k) (shift_term C) (shift_term t)
 (Var 0) (shift_term n) (shift_term D) (shift_term E))) as Z.
 unfold inst in Z;rewrite !result_sub,!family_inst,!instantiate_shift_term in Z.
 change (derives G (Eq A B)->derives G (result F k C t A n D E)->derives G (result F k C t B n D E)) in Z.
 exact (Z H R).
Defined.
Definition within G F v r p A d (M:ready G F) (P:ArithmeticFusedZeroFrameProvider.provider G F)
 (V:derives G (Le (ArithmeticFusedZeroFrameBounds.data F) (box F))) (B:forall i,i<15->derives G (Le (v i) (box F)))
 (S:derives G (state F v (p 0) (p 1))) (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (p 0) (subject r p)))
 (D:derives G (declaration r F p A d)) (H:forall i,derives G (raw F r p A i)):
 derives G (result F (p 0) (p 1) (subject r p) (output r p A) (v 12) (v 13) (v 14)).
Proof.
 pose proof (annotation_equal G F r p A d M N D) as eq.
 pose (c:=Context G F v r p M P V B S (aligned G F r p A N eq H)).
 eapply changed_classifier;[|exact (ArithmeticFusedZeroStructuralExecution.execute _ _ _ _ _ c)].
 destruct r;[apply eq_reflexivity| |apply eq_reflexivity];apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact eq|apply eq_reflexivity].
Defined.
Definition spec_of_clause G F r p A d (M:ready G F) (P:ArithmeticFusedZeroFrameProvider.provider G F)
 (V:derives G (Le (ArithmeticFusedZeroFrameBounds.data F) (box F)))
 (D:derives G (declaration r F p A d)) (H:forall i,derives G (raw F r p A i)):
 derives G (spec F (p 0) (p 1) (subject r p) (output r p A)).
Proof.
 unfold spec,up;rewrite subject_ren,output_ren;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:move G K (fun i=>15+i)) by
 (intros X HX;do 2 apply under;exact (push 15 (box F) G _ HX)) end.
 eapply (within _ (up_family 15 F) Var r (pmap (fun i=>15+i) p) (up 15 A) (up 15 d)).
 - exact (ready_at _ _ _ mv F M).
 - exact (ArithmeticFusedZeroFrameProvider.next _ _ _ mv F P).
 - pose proof (mv _ V) as Z;cbn [rename_formula] in Z;rewrite data_rename in Z;exact Z.
 - intros i Hi;do 2 apply under;exact (ArithmeticClauseAssignments.variable_bound 15 (box F) G i Hi).
 - apply under,here.
 - apply here.
 - pose proof (mv _ D) as Z;rewrite declaration_ren in Z;exact Z.
 - intro i;pose proof (mv _ (H i)) as Z;rewrite raw_ren in Z;exact Z.
Defined.
End ArithmeticFusedZeroStructuralReadback.
Print Assumptions ArithmeticFusedZeroStructuralReadback.spec_of_clause.
