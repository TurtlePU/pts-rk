(** Literal constructor inversion of original counted Standard reduction. Each binary view retains both annotated child paths, the head prefix and the exact count equation; no native reconstruction or normalization premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticWitnessAssignments.
Module ArithmeticStandardViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.

Definition node_rule q:=match q with PiNode=>ArithmeticStandardProgram.product_rule|LamNode=>ArithmeticStandardProgram.lambda_rule|AppNode=>ArithmeticStandardProgram.application_rule end.
Lemma node_size q : local_count (body (node_rule q))=9.
Proof. destruct q;reflexivity. Qed.
Definition node_selection q : plan Context 3 (tag q) ArithmeticStandardProgram.program [node_rule q].
Proof.
 destruct q.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];apply done.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;apply done.
Defined.
Definition node_invert G q V H U T n t c x y (HM:derives G (ArithmeticStandardProgram.model V T (Succ U) H))
 (HF:derives G (ArithmeticStandardProgram.fact V H n t c (binary (tag q) x y))) :
 derives G (program_at [node_rule q] V T (Succ U) H (Succ V) (ArithmeticStandardProgram.query n t c (binary (tag q) x y))).
Proof. eapply prune;[apply node_selection|reflexivity|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Lemma next_substitution q n f : subst_term f (next q n)=next q (subst_term f n).
Proof. destruct q;reflexivity. Qed.
Lemma binary_substitution q x y f : subst_term f (binary (tag q) x y)=binary (tag q) (subst_term f x) (subst_term f y).
Proof. destruct q;reflexivity. Qed.
Definition point q V H U T n t c x y a b h i j:=And (Eq c (Add h (Add i j)))
 (And (ArithmeticStandardProgram.fact V H n a i x)
 (And (ArithmeticStandardProgram.fact V H (next q n) b j y)
 (ArithmeticHeadPathProgram.fact U T n t h (binary (tag q) a b)))).
Definition view q V H U T n t c x y:=exists_block 5 V
 (point q (up 5 V) (up 5 H) (up 5 U) (up 5 T) (up 5 n) (up 5 t) (up 5 c) (up 5 x) (up 5 y) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename q V H U T n t c x y a b h i j f : rename_formula f (point q V H U T n t c x y a b h i j)=
 point q (rename_term f V) (rename_term f H) (rename_term f U) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f x) (rename_term f y) (rename_term f a) (rename_term f b) (rename_term f h) (rename_term f i) (rename_term f j).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !ArithmeticStandardProgram.fact_rename,?ArithmeticHeadPathProgram.fact_rename,next_rename,binary_rename;reflexivity. Qed.
Lemma point_subst q V H U T n t c x y a b h i j f : subst_formula f (point q V H U T n t c x y a b h i j)=
 point q (subst_term f V) (subst_term f H) (subst_term f U) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f x) (subst_term f y) (subst_term f a) (subst_term f b) (subst_term f h) (subst_term f i) (subst_term f j).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !ArithmeticStandardProgram.fact_subst,?ArithmeticHeadPathProgram.fact_subst,next_substitution,binary_substitution;reflexivity. Qed.
Lemma point_bounded q V H U T n t c x y a b h i j : bounded (point q V H U T n t c x y a b h i j).
Proof. unfold point;apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticStandardProgram.fact_bounded|apply bounded_and;[apply ArithmeticStandardProgram.fact_bounded|apply ArithmeticHeadPathProgram.fact_bounded]]]. Qed.
Lemma view_bounded q V H U T n t c x y : bounded (view q V H U T n t c x y).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma view_rename q V H U T n t c x y f : rename_formula f (view q V H U T n t c x y)=
 view q (rename_term f V) (rename_term f H) (rename_term f U) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f x) (rename_term f y).
Proof. unfold view;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma view_subst q V H U T n t c x y f : subst_formula f (view q V H U T n t c x y)=
 view q (subst_term f V) (subst_term f H) (subst_term f U) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f x) (subst_term f y).
Proof. unfold view;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G q V H U T n t c x y a b h i j
 (BA:derives G (Le a V)) (BB:derives G (Le b V)) (BH:derives G (Le h V)) (BI:derives G (Le i V)) (BJ:derives G (Le j V))
 (HP:derives G (point q V H U T n t c x y a b h i j)) : derives G (view q V H U T n t c x y).
Proof. unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun z=>match z with 4=>a|3=>b|2=>h|1=>i|_=>j end)).
 - intros [|[|[|[|[|z]]]]] Hz;try lia;assumption.
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
Definition node_branch G q V H U T n t c x y : branch (node_rule q) G V T (Succ U) H (Succ V)
 (ArithmeticStandardProgram.query n t c (binary (tag q) x y)) (view q V H U T n t c x y).
Proof.
 unfold branch;rewrite node_size;unfold raise;rewrite view_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q) T (Succ U) H (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)]
 [n;t;c;binary (tag q) x y] 0 ltac:(destruct q;reflexivity) (here _ _)) as HN;
 pose proof (argument C (node_rule q) T (Succ U) H (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)]
 [n;t;c;binary (tag q) x y] 1 ltac:(destruct q;reflexivity) (here _ _)) as HT;
 pose proof (argument C (node_rule q) T (Succ U) H (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)]
 [n;t;c;binary (tag q) x y] 2 ltac:(destruct q;reflexivity) (here _ _)) as HC;
 pose proof (argument C (node_rule q) T (Succ U) H (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)]
 [n;t;c;binary (tag q) x y] 3 ltac:(destruct q;reflexivity) (here _ _)) as HE;
 pose proof (recursive_premise C (node_rule q) T (Succ U) H (Succ V)
 (ArithmeticStandardProgram.query n t c (binary (tag q) x y)) 0 Context [Var 0;Var 5;Var 3;Var 7] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HA;
 pose proof (recursive_premise C (node_rule q) T (Succ U) H (Succ V)
 (ArithmeticStandardProgram.query n t c (binary (tag q) x y)) 1 Context [next q (Var 0);Var 6;Var 4;Var 8] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HB;
 pose proof (external_premise C (node_rule q) T (Succ U) H (Succ V)
 (ArithmeticStandardProgram.query n t c (binary (tag q) x y)) 0 Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HH
 end.
 rewrite node_size in HN,HT,HC,HE,HA,HB,HH;cbn [nth] in HN,HT,HC,HE;unfold up in HE;rewrite binary_rename in HE.
 eapply (introduce _ q _ _ _ _ _ _ _ _ _ (Var 5) (Var 6) (Var 2) (Var 3) (Var 4)).
 - apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - unfold point;apply and_intro;[apply symmetry;exact HC|apply and_intro;[|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|exact HA]. split;[exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply binary_first;exact HE|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact HB]. split;[apply next_equal;exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply binary_second;exact HE|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact HH]. split;[exact HN|split;[exact HT|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_view G q V H U T n t c x y (HM:derives G (ArithmeticStandardProgram.model V T (Succ U) H))
 (HF:derives G (ArithmeticStandardProgram.fact V H n t c (binary (tag q) x y))) : derives G (view q V H U T n t c x y).
Proof. eapply run;[|exact (node_invert G q V H U T n t c x y HM HF)];split;[apply node_branch|exact tt]. Defined.

End ArithmeticStandardViews.
