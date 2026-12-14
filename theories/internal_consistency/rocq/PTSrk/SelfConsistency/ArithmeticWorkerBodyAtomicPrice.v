(** Uniform temporary table room and final result digit for a generated
    contraction whose argument is atomic at the current scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticVariableListBounds
 ArithmeticUniformRawReplacement ArithmeticSubstitutionModelRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticFusedZeroBinderPrice
 ArithmeticJointApplicationBounds ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicResult ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticExponentLaws.
Module ArithmeticWorkerBodyAtomicPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Definition push w i:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Push [Zero;w;w;i].
Definition scope w i:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [w;Succ w;i].
Definition result w s:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.SubstituteForm [Succ w;Zero;w;w;w;s].
Lemma input_subst w f:subst_term f (input_limit w)=input_limit (subst_term f w).
Proof. unfold input_limit,identity_limit;cbn [subst_term];rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticVariableListBounds.limit_subst;reflexivity. Qed.
Lemma push_subst w x f:subst_term f (push w x)=push (subst_term f w) (subst_term f x).
Proof. unfold push,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma scope_subst w x f:subst_term f (scope w x)=scope (subst_term f w) (subst_term f x).
Proof. unfold scope,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma result_subst w x f:subst_term f (result w x)=result (subst_term f w) (subst_term f x).
Proof. unfold result,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma id_height : height (identity_limit (Var 0))=39. Proof. vm_compute;reflexivity. Qed.
Lemma input_height : height (input_limit (Var 0))=59. Proof. vm_compute;reflexivity. Qed.
Lemma syntax_height : height (ArithmeticSubstitutionModelRecovery.syntax_limit (Var 0))=70. Proof. vm_compute;reflexivity. Qed.
Lemma original_height : height (ArithmeticRawSubstitutionModelSyntax.target (Var 0))=94. Proof. vm_compute;reflexivity. Qed.
Lemma joint_height : ArithmeticJointApplicationBounds.fixed_height=101. Proof. vm_compute;reflexivity. Qed.
Lemma push_height : height (push (Var 0) (Var 1))=72. Proof. vm_compute;reflexivity. Qed.
Lemma scope_height : height (scope (Var 0) (Var 1))=63. Proof. vm_compute;reflexivity. Qed.
Lemma result_height : height (result (Var 0) (Var 1))=90. Proof. vm_compute;reflexivity. Qed.
Definition original G w:derives G (Le (original_limit w) (iterate 164 w)).
Proof. change (derives G (Le (original_limit w) (iterate (94+70) w)));rewrite iterate_add.
 apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticRawSubstitutionModelSyntax.target_subst original_height).
 apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSubstitutionModelRecovery.syntax_limit_subst syntax_height),reflexive.
Defined.
Definition price G N w (room:derives G (Le (iterate 466 w) (worker_bound N))):derives G (reserve N w).
Proof.
 assert (I:derives G (Le (input_limit w) (iterate 59 w))) by (apply (ArithmeticFusedZeroBinderPrice.one _ _ input_subst input_height),reflexive).
 assert (R:derives G (Le (raw_limit w) (iterate 365 w))).
 { change (derives G (Le (raw_limit w) (iterate (2+(304+59)) w)));rewrite !iterate_add;apply sum_bound.
   - apply ArithmeticFusedZeroBinderPrice.size_bound;exact I.
   - eapply transitive;[apply ArithmeticExponentLaws.lower|]. change (derives G (Le (iterate 1 w) (iterate (304+59) w))).
     apply height_monotone;lia. }
 assert (J:derives G (Le (ArithmeticJointApplicationBounds.limit (raw_limit w)) (iterate 466 w))).
 { eapply transitive;[apply ArithmeticJointApplicationBounds.tower_bound|]. rewrite joint_height.
   change (derives G (Le (iterate 101 (raw_limit w)) (iterate (101+365) w)));rewrite iterate_add;apply monotone;exact R. }
 unfold reserve. apply and_intro.
 - eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticVariableListBounds.limit_subst id_height);apply reflexive|].
   eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room].
 - apply and_intro.
   + eapply transitive;[apply original|eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room]].
   + apply and_intro;[eapply transitive;[exact J|exact room]|]. apply and_intro.
     * eapply transitive with (t:=iterate (72+59) w);[rewrite iterate_add;apply (ArithmeticFusedZeroBinderPrice.two _ _ push_subst push_height);[apply increasing|exact I]|].
       eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room].
     * apply and_intro.
       -- eapply transitive with (t:=iterate (63+59) w);[rewrite iterate_add;apply (ArithmeticFusedZeroBinderPrice.two _ _ scope_subst scope_height);[apply increasing|exact I]|].
          eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room].
       -- eapply transitive with (t:=iterate (90+365) w);[rewrite iterate_add;apply (ArithmeticFusedZeroBinderPrice.two _ _ result_subst result_height);[apply increasing|exact R]|].
          eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room].
Defined.
Definition at_digit G N h M b T i w W (seg:derives G (ArithmeticTowerSyntax.segment h M b T))
 (within:derives G (Le (ArithmeticTowerFixedIteration.advance 466 i) h))
 (from:derives G (ArithmeticBoundedDigits.digitF T b i w))
 (to:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticTowerFixedIteration.advance 466 i) W))
 (carrier:derives G (Le W (worker_bound N))) : derives G (reserve N w).
Proof. apply price;eapply transitive;[|exact carrier]. eapply right_equality;[apply ArithmeticEquality.symmetry;
 exact (ArithmeticTowerFixedIteration.repeated 466 G h M b T i W w seg within to from)|apply reflexive]. Defined.
End ArithmeticWorkerBodyAtomicPrice.
Print Assumptions ArithmeticWorkerBodyAtomicPrice.price.
Print Assumptions ArithmeticWorkerBodyAtomicPrice.at_digit.
