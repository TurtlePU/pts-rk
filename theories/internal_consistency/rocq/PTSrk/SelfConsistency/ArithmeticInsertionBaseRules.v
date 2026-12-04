(** Enter and read admissible bases using their literal finite Separation
    certificate. Decoding recovers the bounded declaration and both original
    guarded facts even from an arbitrary accepted base code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments
  ArithmeticClauseAssignments ArithmeticCallArguments ArithmeticFactTransport ArithmeticOrderDeductions ArithmeticInsertionBaseSyntax.
Module ArithmeticInsertionBaseRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInsertionBaseSyntax.ArithmeticInsertionBaseSyntax.

Definition entries_intro G seed M Q X T n D A
  (HN:derives G (Le n seed)) (HD:derives G (Le D seed)) (HA:derives G (Le A seed))
  (HW:derives G (fact T (Succ X) (slot Wf) [Succ n;binary GExtend D A]))
  (HC:derives G (fact Q (Succ M) Context [Succ n;binary GExtend D A])) :
  derives G (entries seed M Q X T (head n D A)).
Proof.
  pose (f:=fun j=>match j with 0=>n|1=>D|_=>A end).
  unfold entries;rewrite <-(tail_formula 3 f (exists_block 3 seed
    (matrix (up 3 M) (up 3 Q) (up 3 X) (up 3 T) (up 3 (head n D A)) (Var 0) (Var 1) (Var 2)))).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros [|[|[|j]]] Hj;try lia;rewrite tail_term,assign_before by lia;first [exact HN|exact HD|exact HA].
  - rewrite matrix_subst,!assign_up;cbn [subst_term assign extend f].
    apply and_intro;[apply eq_reflexivity|apply and_intro;assumption].
Defined.
Definition introduce G seed M Q X T H n D A (HM:derives G (table seed M Q X T H))
  (HN:derives G (Le n seed)) (HD:derives G (Le D seed)) (HA:derives G (Le A seed))
  (HW:derives G (fact T (Succ X) (slot Wf) [Succ n;binary GExtend D A]))
  (HC:derives G (fact Q (Succ M) Context [Succ n;binary GExtend D A])) :
  derives G (fact H (Succ X) (slot Wf) [Succ n;binary GExtend D A]).
Proof.
  apply and_intro;[eapply and_left;exact HW|].
  pose proof (use_member G _ H (Succ X) (head n D A) HM (and_left _ _ _ HW)) as HE.
  rewrite property_inst in HE;eapply backward;[exact HE|].
  exact (entries_intro G seed M Q X T n D A HN HD HA HW HC).
Defined.
Definition invert G seed M Q X T H n D A (HM:derives G (table seed M Q X T H))
  (HF:derives G (fact H (Succ X) (slot Wf) [Succ n;binary GExtend D A])) :
  derives G (entries seed M Q X T (head n D A)).
Proof.
  pose proof (use_member G _ H (Succ X) (head n D A) HM (and_left _ _ _ HF)) as HE.
  rewrite property_inst in HE;eapply forward;[exact HE|eapply and_right;exact HF].
Defined.
Definition decoded seed M Q X T n D A:=And (Le A seed)
  (And (fact T (Succ X) (slot Wf) [Succ n;binary GExtend D A])
    (fact Q (Succ M) Context [Succ n;binary GExtend D A])).
Lemma decoded_rename seed M Q X T n D A f : rename_formula f (decoded seed M Q X T n D A)=
  decoded (rename_term f seed) (rename_term f M) (rename_term f Q) (rename_term f X) (rename_term f T)
    (rename_term f n) (rename_term f D) (rename_term f A).
Proof. unfold decoded;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Definition values G seed M Q X T n D A n' D' A' (HA:derives G (Le A' seed))
  (HV:derives G (matrix M Q X T (head n D A) n' D' A')) :
  derives G (decoded seed M Q X T n D A).
Proof.
  pose proof (ArithmeticCallArguments.argument G (slot Wf) (slot Wf)
    [Succ n';binary GExtend D' A'] [Succ n;binary GExtend D A] 0 (and_left _ _ _ HV)) as HN.
  pose proof (ArithmeticCallArguments.argument G (slot Wf) (slot Wf)
    [Succ n';binary GExtend D' A'] [Succ n;binary GExtend D A] 1 (and_left _ _ _ HV)) as HD.
  cbn [nth] in HN,HD.
  apply and_intro;[eapply left_equality;[eapply binary_second;exact HD|exact HA]|apply and_intro].
  - eapply transport;[|eapply and_left;eapply and_right;exact HV].
    split;[exact HN|split;[exact HD|exact tt]].
  - eapply transport;[|eapply and_right;eapply and_right;exact HV].
    split;[exact HN|split;[exact HD|exact tt]].
Defined.
Definition properties G seed M Q X T H n D A (HM:derives G (table seed M Q X T H))
  (HF:derives G (fact H (Succ X) (slot Wf) [Succ n;binary GExtend D A])) :
  derives G (decoded seed M Q X T n D A).
Proof.
  pose proof (invert G seed M Q X T H n D A HM HF) as HV.
  unfold entries in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite decoded_rename.
  eapply values;[apply under;exact (variable_bound 3 seed G 2 ltac:(lia))|apply here].
Defined.
End ArithmeticInsertionBaseRules.
Print Assumptions ArithmeticInsertionBaseRules.introduce.
Print Assumptions ArithmeticInsertionBaseRules.properties.
