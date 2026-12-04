(** Shape extraction uses the original model and a smaller query. No new
    carrier, decoded native certificate or output-shape assumption is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticReadbackShapeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Inductive kind:=Normal|Atomic|Weak.
Definition source_op k:=match k with Normal=>ReadN|Atomic=>ReadA|Weak=>WeakTarget end.
Definition target_op k:=match k with Normal=>NShape|Atomic=>AShape|Weak=>WShape end.
Definition source V T k n t d v:=ArithmeticNormalizedFacts.fact T (Succ V) (source_op k) [n;t;d;v].
Definition shape V T k d:=ArithmeticNormalizedFacts.fact T (Succ V) (target_op k) [d].
Definition point V T k d n t v:=Imp (source V T k n t d v) (shape V T k d).
Definition at_code V T k d:=alls 3 V (point (up 3 V) (up 3 T) k (up 3 d) (Var 2) (Var 1) (Var 0)).
Definition joint V T d:=And (at_code V T Normal d) (And (at_code V T Atomic d) (at_code V T Weak d)).
Definition property V T:=joint (shift_term V) (shift_term T) (Var 0).
Lemma source_rename V T k n t d v f : rename_formula f (source V T k n t d v)=
 source (rename_term f V) (rename_term f T) k (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f v).
Proof. unfold source;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma source_subst V T k n t d v f : subst_formula f (source V T k n t d v)=
 source (subst_term f V) (subst_term f T) k (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f v).
Proof. unfold source,ArithmeticNormalizedFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma shape_rename V T k d f : rename_formula f (shape V T k d)=shape (rename_term f V) (rename_term f T) k (rename_term f d).
Proof. unfold shape;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma shape_subst V T k d f : subst_formula f (shape V T k d)=shape (subst_term f V) (subst_term f T) k (subst_term f d).
Proof. unfold shape,ArithmeticNormalizedFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma point_rename V T k d n t v f : rename_formula f (point V T k d n t v)=
 point (rename_term f V) (rename_term f T) k (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite source_rename,shape_rename;reflexivity. Qed.
Lemma point_subst V T k d n t v f : subst_formula f (point V T k d n t v)=
 point (subst_term f V) (subst_term f T) k (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite source_subst,shape_subst;reflexivity. Qed.
Lemma at_bounded V T k d : bounded (at_code V T k d).
Proof. apply alls_bounded,bounded_imp;apply ArithmeticNormalizedFacts.fact_bounded. Qed.
Lemma joint_bounded V T d : bounded (joint V T d).
Proof. apply bounded_and;[apply at_bounded|apply bounded_and;apply at_bounded]. Qed.
Lemma at_rename V T k d f : rename_formula f (at_code V T k d)=at_code (rename_term f V) (rename_term f T) k (rename_term f d).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst V T k d f : subst_formula f (at_code V T k d)=at_code (subst_term f V) (subst_term f T) k (subst_term f d).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma joint_rename V T d f : rename_formula f (joint V T d)=joint (rename_term f V) (rename_term f T) (rename_term f d).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst V T d f : subst_formula f (joint V T d)=joint (subst_term f V) (subst_term f T) (subst_term f d).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst V T d : inst d (property V T)=joint V T d.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T f : rename_formula (lift_rename f) (property V T)=property (rename_term f V) (rename_term f T).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T : past (property V T)=before (property (shift_term V) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition query_smaller G k n t d v : derives G (Le (query (target_op k) [d]) (query (source_op k) [n;t;d;v])).
Proof.
 apply ArithmeticStructuralCallBounds.pair_monotone.
 - destruct k;apply ArithmeticNumeralDeductions.order;cbn;lia.
 - eapply transitive with (t:=tuple_term [d;v]).
   + apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply zero].
   + eapply transitive with (t:=tuple_term [t;d;v]);apply forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition query_bound G V T k n t d v (HF:derives G (source V T k n t d v)) :
 derives G (Le (query (target_op k) [d]) V).
Proof. eapply transitive;[apply query_smaller|apply reflects;eapply and_left;exact HF]. Defined.
Definition query_equal G k d e (HE:derives G (Eq d e)) : derives G (Eq (query (target_op k) [d]) (query (target_op k) [e])).
Proof.
 unfold query,invoke;cbn [tuple_term];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
 apply ArithmeticCallCongruence.pair_equal;[exact HE|apply eq_reflexivity].
Defined.
Definition transport G V T k d e (HE:derives G (Eq d e)) (HS:derives G (shape V T k d)) : derives G (shape V T k e).
Proof. eapply ArithmeticFactTransport.transport;[|exact HS];split;[exact HE|exact tt]. Defined.
Definition use_at G V T k d n t v (HP:derives G (at_code V T k d))
 (HF:derives G (source V T k n t d v)) : derives G (shape V T k d).
Proof.
 pose (a:=fun i=>match i with 0=>v|1=>t|_=>n end).
 assert (HB:forall i,i<3->derives G (Le (a i) V)).
 { intros [|[|[|i]]] Hi;try lia;unfold a;apply reflects;
   first [exact (field_bound G T (Succ V) (slot (source_op k)) [n;t;d;v] 3 HF)|
   exact (field_bound G T (Succ V) (slot (source_op k)) [n;t;d;v] 1 HF)|
   exact (field_bound G T (Succ V) (slot (source_op k)) [n;t;d;v] 0 HF)]. }
 pose proof (assigned 3 G V _ a HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
Definition prior G V T k d e n t v (HP:derives G (before (property V T) d))
 (HE:derives G (Le (Succ e) d)) (HF:derives G (source V T k n t e v)) : derives G (shape V T k e).
Proof.
 pose proof (use_row G _ d e HP HE) as H;rewrite property_inst in H.
 eapply use_at;[|exact HF].
 destruct k;[eapply and_left|eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact H.
Defined.
End ArithmeticReadbackShapeSyntax.
