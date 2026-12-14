(** Select a destination before inspecting the original domain of a flat
    spine. One elementary term prices all domains below the common source
    bound. Only the free domain slot changes between the two evaluations. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticSubstitutionComposition
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticParallelPassBudget
 ArithmeticFusedZeroObserved ArithmeticFusedSpineStep ArithmeticFusedSpineAdvance ArithmeticFusedSpineContinue.
Module ArithmeticFusedSpineAllowance.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ceiling:=ArithmeticFusedZeroObserved.ceiling.
Local Abbreviation scope:=ArithmeticFusedSpineContinue.scope.
Local Abbreviation move:=ArithmeticFusedSpineStep.move.
Definition template O K m (f:nat->term):=ceiling (rename_parameters S O) (rename_parameters S K)
 (Succ (shift_term (f 0))) (ext (shift_term (f 1)) (Var 0)) (shift_term (f 2)) (shift_term (f 3)) (shift_term m) (shift_term m).
Definition price O K m f:=subst_term (replace_zero (scope f)) (template O K m f).
Definition fits O K N m f:=let b:=price O K m f in
 And (Le b (worker_bound N)) (And (Le b (syntax_bound N)) (Le b (normal_bound N))).
Definition domain_slot (i:nat):=match i with 0=>2|S j=>3+j end.
Lemma slot_shift t:rename_term domain_slot (shift_term t)=up 3 t.
Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Lemma slot_parameters P:rename_parameters domain_slot (rename_parameters S P)=up_parameters 3 P.
Proof. unfold up_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply slot_shift. Qed.
Lemma slot O K m f:rename_term domain_slot (template O K m f)=
 ceiling (up_parameters 3 O) (up_parameters 3 K) (Succ (up 3 (f 0))) (ext (up 3 (f 1)) (Var 2))
 (up 3 (f 2)) (up 3 (f 3)) (up 3 m) (up 3 m).
Proof. unfold template;rewrite ArithmeticFusedZeroObserved.ceiling_ren,ArithmeticBinaryConstructors.binary_rename.
 cbn [rename_term];rewrite !slot_shift,!slot_parameters;reflexivity. Qed.
Definition compare G O K m f:derives (context 3 (scope f) G)
 (Le (ceiling (up_parameters 3 O) (up_parameters 3 K) (Succ (up 3 (f 0))) (ext (up 3 (f 1)) (Var 2))
 (up 3 (f 2)) (up 3 (f 3)) (up 3 m) (up 3 m)) (up 3 (price O K m f))).
Proof.
 rewrite <-slot;unfold price,up;rewrite ArithmeticDigitSubstitution.rename_subst_term,<-ArithmeticSubstitutionComposition.term_variables.
 apply ArithmeticParallelPassBudget.expression_monotone. intros [|j];[exact (ArithmeticClauseAssignments.variable_bound 3 (scope f) G 2 ltac:(lia))|apply reflexive].
Defined.
Definition sufficient G O P N m f (B:derives G (fits O (src P) N m f)):derives G (ArithmeticFusedSpineContinue.allowance O P N m f).
Proof.
 pose proof (push 3 (scope f) G _ B) as F;unfold raise,fits in F;cbn [rename_formula] in F.
 pose proof (compare G O (src P) m f) as C.
 apply introduce;unfold ArithmeticFusedSpineAdvance.room,ArithmeticFusedZeroObserved.room.
 apply and_intro;[eapply transitive;[exact C|eapply and_left;exact F]|].
 apply and_intro;[eapply transitive;[exact C|eapply and_left;eapply and_right;exact F]|
 eapply transitive;[exact C|do 2 eapply and_right;exact F]].
Defined.
Definition next G I P O N T H w m f
 (R:derives G (ArithmeticFusedSpineAdvance.resource I P O N T H w m f))
 (A:derives G (ArithmeticFusedSpineAdvance.earlier O P H w f))
 (W:derives G (ArithmeticFusedSpineAdvance.operation O P T m f)) (B:derives G (fits O (src P) N m f)):
 derives G (ArithmeticFusedSpineContinue.retained O P N m f).
Proof. exact (ArithmeticFusedSpineContinue.next _ _ _ _ _ _ _ _ _ _ R A W (sufficient _ _ _ _ _ _ B)). Defined.
End ArithmeticFusedSpineAllowance.
Print Assumptions ArithmeticFusedSpineAllowance.sufficient.
Print Assumptions ArithmeticFusedSpineAllowance.next.
