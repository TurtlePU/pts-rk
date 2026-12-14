(** The three actual offset graphs agree on every annotated constructor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceVariables ArithmeticOffsetShiftCoherenceNodes ArithmeticOffsetShiftCoherenceSteps ArithmeticNaturalInjectivity ArithmeticCallCongruence ArithmeticTreeCodes ArithmeticFusedFutureMixedSyntax ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticScopeWeakeningSteps.
Module ArithmeticFusedFutureMixedCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOffsetShiftCoherenceSyntax.ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftCoherenceSteps.ArithmeticOffsetShiftCoherenceSteps ArithmeticFusedFutureMixedSyntax.ArithmeticFusedFutureMixedSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallCongruence.ArithmeticCallCongruence.

Local Abbreviation sc P n t:=(fact (syntax_table P) (Succ (offset_bound P)) Scope [n;t]).
Local Abbreviation num P a i:=(fact (syntax_table P) (Succ (offset_bound P)) Natural [a;i]).
Local Abbreviation ix:=ArithmeticIndexOffset.offset.
Local Abbreviation vvar a:=(unary TVar a).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition subject G P k d t u v (eq:derives G (Eq t u)) (sh:derives G (renamed P k d t v)):derives G (renamed P k d u v).
Proof. eapply transport;[|exact sh];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|split;[apply eq_reflexivity|exact tt]]]]. Defined.
Definition index G i k d e a b c z (ik:derives G (Le i k)) (kd:derives G (Le k (Add i d)))
 (ab:derives G (ix i d a b)) (bc:derives G (ix k e b c)) (az:derives G (ix i (Add d e) a z)):derives G (Eq c z).
Proof. eapply or_elim;[apply (ArithmeticDiscreteOrder.compare G i a)| |].
 - match goal with |-derives ?J _=>pose proof (ArithmeticIndexOffset.above_value J i d a b (here _ _) (under _ _ _ ab)) as eb end.
   assert (kb:derives _ (Le k b)) by (eapply right_equality;[apply symmetry;exact eb|eapply transitive;[apply under;exact kd|apply ArithmeticAdditionOrder.monotone;[apply here|apply reflexive]]]).
   eapply ArithmeticEquality.transitivity;[eapply ArithmeticIndexOffset.above_value;[exact kb|apply under;exact bc]|].
   eapply ArithmeticEquality.transitivity;[apply addition;[exact eb|apply eq_reflexivity]|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|apply symmetry;eapply ArithmeticIndexOffset.above_value;[apply here|apply under;exact az]].
 - match goal with |-derives ?J _=>pose proof (ArithmeticIndexOffset.below_value J i d a b (here _ _) (under _ _ _ ab)) as eb end.
   assert (kb:derives _ (Le (Succ b) k)) by (eapply left_equality;[apply successor,symmetry;exact eb|eapply transitive;[apply here|apply under;exact ik]]).
   eapply ArithmeticEquality.transitivity;[eapply ArithmeticIndexOffset.below_value;[exact kb|apply under;exact bc]|].
   eapply ArithmeticEquality.transitivity;[exact eb|apply symmetry;eapply ArithmeticIndexOffset.below_value;[apply here|apply under;exact az]].
Defined.
Definition universe G P i k d e a u v z (hp:derives G (conditions P)) (h:derives G (edges P (unary TSort a) i k d e u v z)):derives G (Eq v z).
Proof. pose proof (offset_model _ _ hp) as m. pose proof (sort_value _ _ _ _ _ i d a u m ltac:(field h)) as first.
 eapply ArithmeticEquality.transitivity;[exact (sort_value _ _ _ _ _ k e a v m (subject _ P _ _ _ _ v first ltac:(field h)))|apply symmetry;exact (sort_value _ _ _ _ _ i (Add d e) a z m ltac:(field h))].
Defined.
Definition var_data P i k d e a j u v z:=And (num P a j) (edges P (vvar a) i k d e u v z).
Lemma var_ren P i k d e a j u v z g:rename_formula g (var_data P i k d e a j u v z)=var_data (rename_parameters g P) (rename_term g i) (rename_term g k) (rename_term g d) (rename_term g e) (rename_term g a) (rename_term g j) (rename_term g u) (rename_term g v) (rename_term g z).
Proof. unfold var_data;cbn [rename_formula];rewrite fact_rename,edges_ren,unary_rename;reflexivity. Qed.
Definition node_data q P n i k d e a b u v z:=And (at_code P a) (And (at_code P b) (And (sc P n a) (And (sc P (next q n) b)
 (edges P (binary (tag q) a b) i k d e u v z)))).
Lemma node_ren q P n i k d e a b u v z g:rename_formula g (node_data q P n i k d e a b u v z)=node_data q (rename_parameters g P) (rename_term g n) (rename_term g i) (rename_term g k) (rename_term g d) (rename_term g e) (rename_term g a) (rename_term g b) (rename_term g u) (rename_term g v) (rename_term g z).
Proof. unfold node_data;cbn [rename_formula];rewrite !at_rename,!fact_rename,edges_ren,binary_rename;cbn [map];rewrite next_rename;reflexivity. Qed.
Local Abbreviation vp P k d j u a i:=(ArithmeticOffsetShiftIndexSyntax.point (syntax_table P) (Succ (offset_bound P)) k d j u a i).
Local Abbreviation np q P k d a b u x y:=(ArithmeticOffsetShiftNodeView.point q (offset_table P) (Succ (offset_bound P)) k d a b u x y).
Definition var_values G P i k d e a j u v z x y r s l m (hp:derives G (conditions P)) (h:derives G (var_data P i k d e a j u v z))
 (sc1:derives G (vp P i d j u x y)) (sc2:derives G (vp P k e y v r s)) (sc3:derives G (vp P i (Add d e) j z l m)):derives G (Eq v z).
Proof.

 pose proof (index G i k d e j y s m ltac:(field (and_right _ _ _ h)) ltac:(field (and_right _ _ _ h)) ltac:(field sc1) ltac:(field sc2) ltac:(field sc3)) as e0.
 eapply ArithmeticEquality.transitivity;[field sc2|]. eapply ArithmeticEquality.transitivity;[|apply symmetry;field sc3].
 unfold unary;apply pair_equal;[apply eq_reflexivity|].
 eapply (ArithmeticNaturalInjectivity.natural_injective _ _ _ r m l);[exact (original_model _ _ hp)| |field sc3].
 eapply two_equal;[apply eq_reflexivity|exact e0|field sc2].
Defined.
Definition var_second G P i k d e a j u v z x y r s (hp:derives G (conditions P)) (h:derives G (var_data P i k d e a j u v z))
 (sc1:derives G (vp P i d j u x y)) (sc2:derives G (vp P k e y v r s)):derives G (Eq v z).
Proof.
 pose proof (offset_model _ _ hp) as om.
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G _ _ _ i (Add d e) a j z (original_model _ _ hp) om ltac:(field h) ltac:(field h)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite conditions_rename in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite var_ren in zh.
 pose proof (push 2 (offset_bound P) G _ sc1) as zsc1;unfold raise in zsc1;rewrite ArithmeticOffsetShiftIndexSyntax.point_rename in zsc1.
 pose proof (push 2 (offset_bound P) G _ sc2) as zsc2;unfold raise in zsc2;rewrite ArithmeticOffsetShiftIndexSyntax.point_rename in zsc2.
 unfold ArithmeticOffsetShiftIndexSyntax.result in obs;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact obs]. unfold raise;cbn [rename_formula].
 eapply (var_values _ (up_parameters 2 P) (up 2 i) (up 2 k) (up 2 d) (up 2 e) (up 2 a) (up 2 j) (up 2 u) (up 2 v) (up 2 z) (up 2 x) (up 2 y) (up 2 r) (up 2 s) (Var 1) (Var 0));[apply under;exact zhp|apply under;exact zh|apply under;exact zsc1|apply under;exact zsc2|apply here].
Defined.
Definition var_first G P i k d e a j u v z x y (hp:derives G (conditions P)) (h:derives G (var_data P i k d e a j u v z))
 (sc1:derives G (vp P i d j u x y)):derives G (Eq v z).
Proof.
 pose proof (offset_model _ _ hp) as om.
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G _ _ _ k e x y v (original_model _ _ hp) om ltac:(field sc1) (subject _ P _ _ _ _ v ltac:(field sc1) ltac:(field h))) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite conditions_rename in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite var_ren in zh.
 pose proof (push 2 (offset_bound P) G _ sc1) as zsc1;unfold raise in zsc1;rewrite ArithmeticOffsetShiftIndexSyntax.point_rename in zsc1.
 unfold ArithmeticOffsetShiftIndexSyntax.result in obs;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact obs]. unfold raise;cbn [rename_formula].
 eapply (var_second _ (up_parameters 2 P) (up 2 i) (up 2 k) (up 2 d) (up 2 e) (up 2 a) (up 2 j) (up 2 u) (up 2 v) (up 2 z) (up 2 x) (up 2 y) (Var 1) (Var 0));[apply under;exact zhp|apply under;exact zh|apply under;exact zsc1|apply here].
Defined.
Definition var G P i k d e a j u v z (hp:derives G (conditions P)) (h:derives G (var_data P i k d e a j u v z))
 :derives G (Eq v z).
Proof.
 pose proof (offset_model _ _ hp) as om.
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G _ _ _ i d a j u (original_model _ _ hp) om ltac:(field h) ltac:(field h)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite conditions_rename in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite var_ren in zh.
 unfold ArithmeticOffsetShiftIndexSyntax.result in obs;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact obs]. unfold raise;cbn [rename_formula].
 eapply (var_first _ (up_parameters 2 P) (up 2 i) (up 2 k) (up 2 d) (up 2 e) (up 2 a) (up 2 j) (up 2 u) (up 2 v) (up 2 z) (Var 1) (Var 0));[apply under;exact zhp|apply under;exact zh|apply here].
Defined.
Definition node_values G q P n i k d e a b u v z x y r s l m (hp:derives G (conditions P)) (h:derives G (node_data q P n i k d e a b u v z))
 (sc1:derives G (np q P i d a b u x y)) (sc2:derives G (np q P k e x y v r s)) (sc3:derives G (np q P i (Add d e) a b z l m)):derives G (Eq v z).
Proof.

 eapply ArithmeticEquality.transitivity;[field sc2|]. eapply ArithmeticEquality.transitivity;[|apply symmetry;field sc3].
 apply binary_equal.
 - eapply (use_at _ P a n i k d e x r l);[field h|field h|unfold edges;repeat first [field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))))|field sc1|field sc2|field sc3|apply and_intro]].
 - pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as hedges.
   eapply (use_at _ P b (next q n) (next q i) (next q k) d e y s m);[field h|field h|unfold edges;apply and_intro].
   + apply ArithmeticScopeWeakeningSteps.next_monotone;field hedges.
   + apply and_intro;[|repeat first [field sc1|field sc2|field sc3|apply and_intro]].
     destruct q;cbn [next];first [solve [eapply right_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|apply ArithmeticSuccessorDeductions.successor_monotone;field hedges]]|field hedges].
Defined.
Definition node_second G q P n i k d e a b u v z x y r s (hp:derives G (conditions P)) (h:derives G (node_data q P n i k d e a b u v z))
 (sc1:derives G (np q P i d a b u x y)) (sc2:derives G (np q P k e x y v r s)):derives G (Eq v z).
Proof.
 pose proof (offset_model _ _ hp) as om.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q _ _ _ _ i (Add d e) a b z om ltac:(field h)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite conditions_rename in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite node_ren in zh.
 pose proof (push 2 (offset_bound P) G _ sc1) as zsc1;unfold raise in zsc1;rewrite ArithmeticOffsetShiftNodeView.point_rename in zsc1.
 pose proof (push 2 (offset_bound P) G _ sc2) as zsc2;unfold raise in zsc2;rewrite ArithmeticOffsetShiftNodeView.point_rename in zsc2.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact obs]. unfold raise;cbn [rename_formula].
 eapply (node_values _ q (up_parameters 2 P) (up 2 n) (up 2 i) (up 2 k) (up 2 d) (up 2 e) (up 2 a) (up 2 b) (up 2 u) (up 2 v) (up 2 z) (up 2 x) (up 2 y) (up 2 r) (up 2 s) (Var 1) (Var 0));[apply under;exact zhp|apply under;exact zh|apply under;exact zsc1|apply under;exact zsc2|apply here].
Defined.
Definition node_first G q P n i k d e a b u v z x y (hp:derives G (conditions P)) (h:derives G (node_data q P n i k d e a b u v z))
 (sc1:derives G (np q P i d a b u x y)):derives G (Eq v z).
Proof.
 pose proof (offset_model _ _ hp) as om.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q _ _ _ _ k e x y v om (subject _ P _ _ _ _ v ltac:(field sc1) ltac:(field h))) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite conditions_rename in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite node_ren in zh.
 pose proof (push 2 (offset_bound P) G _ sc1) as zsc1;unfold raise in zsc1;rewrite ArithmeticOffsetShiftNodeView.point_rename in zsc1.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact obs]. unfold raise;cbn [rename_formula].
 eapply (node_second _ q (up_parameters 2 P) (up 2 n) (up 2 i) (up 2 k) (up 2 d) (up 2 e) (up 2 a) (up 2 b) (up 2 u) (up 2 v) (up 2 z) (up 2 x) (up 2 y) (Var 1) (Var 0));[apply under;exact zhp|apply under;exact zh|apply under;exact zsc1|apply here].
Defined.
Definition node G q P n i k d e a b u v z (hp:derives G (conditions P)) (h:derives G (node_data q P n i k d e a b u v z))
 :derives G (Eq v z).
Proof.
 pose proof (offset_model _ _ hp) as om.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q _ _ _ _ i d a b u om ltac:(field h)) as obs.
 pose proof (push 2 (offset_bound P) G _ hp) as zhp;unfold raise in zhp;rewrite conditions_rename in zhp.
 pose proof (push 2 (offset_bound P) G _ h) as zh;unfold raise in zh;rewrite node_ren in zh.
 unfold ArithmeticOffsetShiftNodeView.result in obs;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact obs]. unfold raise;cbn [rename_formula].
 eapply (node_first _ q (up_parameters 2 P) (up 2 n) (up 2 i) (up 2 k) (up 2 d) (up 2 e) (up 2 a) (up 2 b) (up 2 u) (up 2 v) (up 2 z) (Var 1) (Var 0));[apply under;exact zhp|apply under;exact zh|apply here].
Defined.
End ArithmeticFusedFutureMixedCases.
Print Assumptions ArithmeticFusedFutureMixedCases.var.
Print Assumptions ArithmeticFusedFutureMixedCases.node.
