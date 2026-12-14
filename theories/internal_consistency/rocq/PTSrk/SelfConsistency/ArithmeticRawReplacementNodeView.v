(** Bounded inversion of raw replacement at all annotated binary nodes. The binder map is retained as an actual graph fact; application keeps its original environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion ArithmeticWitnessAssignments ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes.
Module ArithmeticRawReplacementNodeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition lifted E:=binary GExtend E (unary TVar Zero).
Definition environment q E D:=match q with AppNode=>E|_=>lifted D end.
Definition link q T h E D:=match q with AppNode=>Eq Zero Zero|_=>fact T h Map [E;D] end.
Lemma environment_rename q E D rho : rename_term rho (environment q E D)=environment q (rename_term rho E) (rename_term rho D).
Proof. destruct q;unfold environment,lifted;rewrite ?binary_rename,?unary_rename;reflexivity. Qed.
Lemma link_rename q T h E D rho : rename_formula rho (link q T h E D)=link q (rename_term rho T) (rename_term rho h) (rename_term rho E) (rename_term rho D).
Proof. destruct q;cbn [link];rewrite ?fact_rename;reflexivity. Qed.
Lemma link_subst q T h E D rho : subst_formula rho (link q T h E D)=link q (subst_term rho T) (subst_term rho h) (subst_term rho E) (subst_term rho D).
Proof. destruct q;cbn [link];rewrite ?fact_subst;reflexivity. Qed.
Definition point q T h n E a b v x y D:=And (Eq v (binary (tag q) x y))
 (And (fact T h Replace [n;E;a;x])
 (And (link q T h E D) (fact T h Replace [next q n;environment q E D;b;y]))).
Definition result q W T n E a b v:=exists_block 3 W
 (point q (up 3 T) (Succ (up 3 W)) (up 3 n) (up 3 E) (up 3 a) (up 3 b) (up 3 v) (Var 2) (Var 1) (Var 0)).
Lemma point_rename q T h n E a b v x y D rho : rename_formula rho (point q T h n E a b v x y D)=
 point q (rename_term rho T) (rename_term rho h) (rename_term rho n) (rename_term rho E) (rename_term rho a) (rename_term rho b) (rename_term rho v) (rename_term rho x) (rename_term rho y) (rename_term rho D).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,!fact_rename,link_rename;cbn [map];rewrite next_rename,environment_rename;reflexivity. Qed.
Lemma point_subst q T h n E a b v x y D rho : subst_formula rho (point q T h n E a b v x y D)=
 point q (subst_term rho T) (subst_term rho h) (subst_term rho n) (subst_term rho E) (subst_term rho a) (subst_term rho b) (subst_term rho v) (subst_term rho x) (subst_term rho y) (subst_term rho D).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,link_subst;destruct q;reflexivity. Qed.
Lemma result_rename q W T n E a b v rho : rename_formula rho (result q W T n E a b v)=
 result q (rename_term rho W) (rename_term rho T) (rename_term rho n) (rename_term rho E) (rename_term rho a) (rename_term rho b) (rename_term rho v).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;reflexivity. Qed.
Definition introduce G q W T n E a b v x y D (BD:derives G (Le D W))
 (HE:derives G (Eq v (binary (tag q) x y)))
 (HA:derives G (fact T (Succ W) Replace [n;E;a;x]))
 (HL:derives G (link q T (Succ W) E D))
 (HB:derives G (fact T (Succ W) Replace [next q n;environment q E D;b;y])) : derives G (result q W T n E a b v).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>D|1=>y|_=>x end)).
 - intros [|[|[|z]]] Hz;try lia;[exact BD| |];apply reflects;
   first [exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot Replace) [next q n;environment q E D;b;y] 3 HB)|
   exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot Replace) [n;E;a;x] 3 HA)].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
   apply and_intro;[exact HE|apply and_intro;[exact HA|apply and_intro;assumption]].
Defined.
Definition product_branch G W R d T n E a b v :
 branch (binder_rule false) G W R d T (Succ W) (query Replace [n;E;binary (tag PiNode) a b;v]) (result PiNode W T n E a b v).
Proof.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (binder_rule false) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag PiNode) (Var 2) (Var 3);binary (tag PiNode) (Var 4) (Var 5)]
 [n;E;binary (tag PiNode) a b;v] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C (binder_rule false) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag PiNode) (Var 2) (Var 3);binary (tag PiNode) (Var 4) (Var 5)]
 [n;E;binary (tag PiNode) a b;v] 1 eq_refl (here _ _)) as HE;
 pose proof (argument C (binder_rule false) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag PiNode) (Var 2) (Var 3);binary (tag PiNode) (Var 4) (Var 5)]
 [n;E;binary (tag PiNode) a b;v] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C (binder_rule false) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag PiNode) (Var 2) (Var 3);binary (tag PiNode) (Var 4) (Var 5)]
 [n;E;binary (tag PiNode) a b;v] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (binder_rule false) R d T (Succ W) (query Replace [n;E;binary (tag PiNode) a b;v]) 0 (slot Replace)
 [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C (binder_rule false) R d T (Succ W) (query Replace [n;E;binary (tag PiNode) a b;v]) 2 (slot Replace)
 [next PiNode (Var 0);binary GExtend (Var 6) (unary TVar Zero);Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HB;
 pose proof (recursive_premise C (binder_rule false) R d T (Succ W) (query Replace [n;E;binary (tag PiNode) a b;v]) 1 (slot Map)
 [Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HL end.
 cbn [nth] in HN,HE,HI,HO;unfold up in HI;rewrite binary_rename in HI.
 eapply (introduce _ PiNode _ _ _ _ _ _ _ (Var 4) (Var 5) (Var 6));[|apply symmetry;exact HO| | |].
 - apply under;exact (variable_bound 7 W G 6 ltac:(lia)).
 - eapply transport;[|exact HA];split;[exact HN|split;[exact HE|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HL];split;[exact HE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact HB];split;[apply next_equal;exact HN|split;[apply eq_reflexivity|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition lambda_branch G W R d T n E a b v :
 branch (binder_rule true) G W R d T (Succ W) (query Replace [n;E;binary (tag LamNode) a b;v]) (result LamNode W T n E a b v).
Proof.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (binder_rule true) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag LamNode) (Var 2) (Var 3);binary (tag LamNode) (Var 4) (Var 5)]
 [n;E;binary (tag LamNode) a b;v] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C (binder_rule true) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag LamNode) (Var 2) (Var 3);binary (tag LamNode) (Var 4) (Var 5)]
 [n;E;binary (tag LamNode) a b;v] 1 eq_refl (here _ _)) as HE;
 pose proof (argument C (binder_rule true) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag LamNode) (Var 2) (Var 3);binary (tag LamNode) (Var 4) (Var 5)]
 [n;E;binary (tag LamNode) a b;v] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C (binder_rule true) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag LamNode) (Var 2) (Var 3);binary (tag LamNode) (Var 4) (Var 5)]
 [n;E;binary (tag LamNode) a b;v] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (binder_rule true) R d T (Succ W) (query Replace [n;E;binary (tag LamNode) a b;v]) 0 (slot Replace)
 [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C (binder_rule true) R d T (Succ W) (query Replace [n;E;binary (tag LamNode) a b;v]) 2 (slot Replace)
 [next LamNode (Var 0);binary GExtend (Var 6) (unary TVar Zero);Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HB;
 pose proof (recursive_premise C (binder_rule true) R d T (Succ W) (query Replace [n;E;binary (tag LamNode) a b;v]) 1 (slot Map)
 [Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HL end.
 cbn [nth] in HN,HE,HI,HO;unfold up in HI;rewrite binary_rename in HI.
 eapply (introduce _ LamNode _ _ _ _ _ _ _ (Var 4) (Var 5) (Var 6));[|apply symmetry;exact HO| | |].
 - apply under;exact (variable_bound 7 W G 6 ltac:(lia)).
 - eapply transport;[|exact HA];split;[exact HN|split;[exact HE|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HL];split;[exact HE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact HB];split;[apply next_equal;exact HN|split;[apply eq_reflexivity|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition application_branch G W R d T n E a b v :
 branch (application_rule) G W R d T (Succ W) (query Replace [n;E;binary (tag AppNode) a b;v]) (result AppNode W T n E a b v).
Proof.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (application_rule) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag AppNode) (Var 2) (Var 3);binary (tag AppNode) (Var 4) (Var 5)]
 [n;E;binary (tag AppNode) a b;v] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C (application_rule) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag AppNode) (Var 2) (Var 3);binary (tag AppNode) (Var 4) (Var 5)]
 [n;E;binary (tag AppNode) a b;v] 1 eq_refl (here _ _)) as HE;
 pose proof (argument C (application_rule) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag AppNode) (Var 2) (Var 3);binary (tag AppNode) (Var 4) (Var 5)]
 [n;E;binary (tag AppNode) a b;v] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C (application_rule) R d T (Succ W) (slot Replace) [Var 0;Var 1;binary (tag AppNode) (Var 2) (Var 3);binary (tag AppNode) (Var 4) (Var 5)]
 [n;E;binary (tag AppNode) a b;v] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (application_rule) R d T (Succ W) (query Replace [n;E;binary (tag AppNode) a b;v]) 0 (slot Replace)
 [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C (application_rule) R d T (Succ W) (query Replace [n;E;binary (tag AppNode) a b;v]) 1 (slot Replace)
 [next AppNode (Var 0);Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 cbn [nth] in HN,HE,HI,HO;unfold up in HI;rewrite binary_rename in HI.
 eapply (introduce _ AppNode _ _ _ _ _ _ _ (Var 4) (Var 5) (Zero));[|apply symmetry;exact HO| | |].
 - apply ArithmeticOrderDeductions.zero.
 - eapply transport;[|exact HA];split;[exact HN|split;[exact HE|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - apply eq_reflexivity.
 - eapply transport;[|exact HB];split;[apply next_equal;exact HN|split;[exact HE|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_view G q W R d T n E a b v (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (fact T (Succ W) Replace [n;E;binary (tag q) a b;v])) : derives G (result q W T n E a b v).
Proof.
 pose proof (ArithmeticRawReplacementInversion.replace_invert G (tag q) W R d T (Succ W) n E
 (ArithmeticTreeCodes.pair_term a b) v HM HF) as HH.
 destruct q;eapply run;[|exact HH| |exact HH| |exact HH];split;[apply product_branch|exact tt|apply lambda_branch|exact tt|apply application_branch|exact tt].
Defined.

End ArithmeticRawReplacementNodeView.
