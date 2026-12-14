(** Lookup completion remembers the original unshifted declaration. The
    enclosing shifts are direct bounded offsets, avoiding repeated growth of
    a coarse envelope. Source scope and every original lookup are literal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds.
Module ArithmeticContextLookupTotalSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.

Definition covers P B:=And (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P))
 (And (Le (ArithmeticSerializationBounds.limit B) (completion_bound P))
 (Le (invoke Lookup [B;B;offset_bound P]) (completion_bound P))).
Lemma covers_rename P B f : rename_formula f (covers P B)=covers (rename_parameters f P) (rename_term f B).
Proof. unfold covers;cbn [rename_formula];rewrite ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticSerializationBounds.limit_rename,invoke_rename;reflexivity. Qed.
Definition witness P B R D i m a u:=And (fact R (Succ B) Scope [m;a])
 (And (renamed P Zero (Succ i) a u)
 (fact (completion_table P) (Succ (completion_bound P)) Lookup [D;i;u])).
Definition result P B R D i:=exists_block 3 (Add B (offset_bound P))
 (witness (up_parameters 3 P) (up 3 B) (up 3 R) (up 3 D) (up 3 i) (Var 2) (Var 1) (Var 0)).
Definition point P B R D n i:=Imp (fact R (Succ B) Context [n;D])
 (Imp (Le (Succ i) n) (result P B R D i)).
Definition at_code P B R D:=alls 2 B
 (point (up_parameters 2 P) (up 2 B) (up 2 R) (up 2 D) (Var 1) (Var 0)).
Definition property P B R:=at_code (rename_parameters S P) (shift_term B) (shift_term R) (Var 0).
Lemma witness_bounded P B R D i m a u : bounded (witness P B R D i m a u).
Proof. unfold witness,renamed;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma result_bounded P B R D i : bounded (result P B R D i).
Proof. apply exists_bounded,witness_bounded. Qed.
Lemma point_bounded P B R D n i : bounded (point P B R D n i).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply result_bounded]]. Qed.
Lemma at_bounded P B R D : bounded (at_code P B R D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma witness_rename P B R D i m a u f : rename_formula f (witness P B R D i m a u)=witness (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f D) (rename_term f i) (rename_term f m) (rename_term f a) (rename_term f u).
Proof. unfold witness;cbn [rename_formula rename_term];rewrite !fact_rename,renamed_rename;reflexivity. Qed.
Lemma witness_subst P B R D i m a u f : subst_formula f (witness P B R D i m a u)=witness (subst_parameters f P) (subst_term f B) (subst_term f R) (subst_term f D) (subst_term f i) (subst_term f m) (subst_term f a) (subst_term f u).
Proof. unfold witness;cbn [subst_formula subst_term];rewrite !fact_subst,renamed_subst;reflexivity. Qed.
Lemma result_rename P B R D i f : rename_formula f (result P B R D i)=result (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f D) (rename_term f i).
Proof. unfold result;rewrite block_rename,witness_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma result_subst P B R D i f : subst_formula f (result P B R D i)=result (subst_parameters f P) (subst_term f B) (subst_term f R) (subst_term f D) (subst_term f i).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,witness_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma point_rename P B R D n i f : rename_formula f (point P B R D n i)=point (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f D) (rename_term f n) (rename_term f i).
Proof. unfold point;cbn [rename_formula rename_term];rewrite fact_rename,result_rename;reflexivity. Qed.
Lemma point_subst P B R D n i f : subst_formula f (point P B R D n i)=point (subst_parameters f P) (subst_term f B) (subst_term f R) (subst_term f D) (subst_term f n) (subst_term f i).
Proof. unfold point;cbn [subst_formula subst_term];rewrite fact_subst,result_subst;reflexivity. Qed.
Lemma at_rename P B R D f : rename_formula f (at_code P B R D)=at_code (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P B R D f : subst_formula f (at_code P B R D)=at_code (subst_parameters f P) (subst_term f B) (subst_term f R) (subst_term f D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P B R D : inst D (property P B R)=at_code P B R D.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P B R f : rename_formula (lift_rename f) (property P B R)=
 property (rename_parameters f P) (rename_term f B) (rename_term f R).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P B R : past (property P B R)=
 before (property (rename_parameters S P) (shift_term B) (shift_term R)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition introduce G P B R D i m a u
 (HS:derives G (fact R (Succ B) Scope [m;a])) (HO:derives G (renamed P Zero (Succ i) a u))
 (HL:derives G (fact (completion_table P) (Succ (completion_bound P)) Lookup [D;i;u])) : derives G (result P B R D i).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>u|1=>a|_=>m end)).
 - intros [|[|[|z]]] Hz;try lia;eapply transitive.
   + exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P Zero (Succ i) a u 3 HO).
   + apply ArithmeticDigitBounds.extend_left.
   + apply reflects;exact (field_bound G R (Succ B) Scope [m;a] 1 HS).
   + apply extend_right.
   + apply reflects;exact (field_bound G R (Succ B) Scope [m;a] 0 HS).
   + apply extend_right.
 - rewrite witness_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HS|apply and_intro;assumption].
Defined.
Definition use_at G P B R D n i (HP:derives G (at_code P B R D))
 (HF:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n)) : derives G (result P B R D i).
Proof.
 assert (BN:derives G (Le n B)) by (apply reflects;exact (field_bound G R (Succ B) Context [n;D] 0 HF)).
 pose (a:=fun z=>match z with 0=>i|_=>n end).
 assert (HA:forall z,z<2->derives G (Le (a z) B)).
 { intros [|[|z]] Hz;try lia;unfold a;[eapply transitive;[apply forget_successor;exact HI|exact BN]|exact BN]. }
 pose proof (assigned 2 G B _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HI).
Defined.
Definition prior G P B R D C (HP:derives G (before (property P B R) D)) (HC:derives G (Le (Succ C) D)) : derives G (at_code P B R C).
Proof. pose proof (use_row G _ D C HP HC) as H;rewrite property_inst in H;exact H. Defined.
Definition context_equal G P B R D i E (HE:derives G (Eq D E)) (H:derives G (result P B R D i)) :
 derives G (result P B R E i).
Proof.
 pose proof (eq_subst G D E (result (rename_parameters S P) (shift_term B) (shift_term R) (Var 0) (shift_term i))) as K.
 unfold inst in K;rewrite !result_subst,!parameters_inst in K;cbn [subst_term replace_zero] in K;rewrite !instantiate_shift_term in K;exact (K HE H).
Defined.
Definition index_equal G P B R D i j (HE:derives G (Eq i j)) (H:derives G (result P B R D i)) :
 derives G (result P B R D j).
Proof.
 pose proof (eq_subst G i j (result (rename_parameters S P) (shift_term B) (shift_term R) (shift_term D) (Var 0))) as K.
 unfold inst in K;rewrite !result_subst,!parameters_inst in K;cbn [subst_term replace_zero] in K;rewrite !instantiate_shift_term in K;exact (K HE H).
Defined.
Definition head_bound G P B D i u (HC:derives G (covers P B))
 (BD:derives G (Le D B)) (BI:derives G (Le i B)) (BU:derives G (Le u (offset_bound P))) :
 derives G (Le (invoke Lookup [D;i;u]) (completion_bound P)).
Proof. eapply transitive;[|eapply and_right;eapply and_right;exact HC].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BD|apply pair_monotone;[exact BI|apply pair_monotone;[exact BU|apply reflexive]]]]. Defined.
End ArithmeticContextLookupTotalSyntax.
Print Assumptions ArithmeticContextLookupTotalSyntax.use_at.
