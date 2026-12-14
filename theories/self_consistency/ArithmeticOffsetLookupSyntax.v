(** Bounded context lookup map for direct-offset typing transport. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticIndexOffset ArithmeticIndexOffsetBinder.
Module ArithmeticOffsetLookupSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax.
Definition bound P B:=Add (Add B (source_bound P)) (offset_bound P).
Definition point P B R W T D E k d i a j b:=
 Imp (fact R (Succ B) Lookup [D;i;a])
 (Imp (ArithmeticIndexOffset.offset k d i j)
 (Imp (offset P k d a b) (fact T (Succ W) Lookup [E;j;b]))).
Definition mapped P B R W T D E k d:=alls 4 (bound P B)
 (point (up_parameters 4 P) (up 4 B) (up 4 R) (up 4 W) (up 4 T)
 (up 4 D) (up 4 E) (up 4 k) (up 4 d) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma mapped_bounded P B R W T D E k d : bounded (mapped P B R W T D E k d).
Proof. apply alls_bounded;unfold point;repeat apply bounded_imp;
 first [apply fact_bounded|apply ArithmeticIndexOffset.offset_bounded]. Qed.
Lemma bound_rename P B f : rename_term f (bound P B)=bound (rename_parameters f P) (rename_term f B).
Proof. reflexivity. Qed.
Lemma point_rename P B R W T D E k d i a j b f : rename_formula f (point P B R W T D E k d i a j b)=point (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f E) (rename_term f k) (rename_term f d) (rename_term f i) (rename_term f a) (rename_term f j) (rename_term f b).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,ArithmeticIndexOffset.offset_rename,offset_rename;reflexivity. Qed.
Lemma mapped_rename P B R W T D E k d f : rename_formula f (mapped P B R W T D E k d)=mapped (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f E) (rename_term f k) (rename_term f d).
Proof. unfold mapped;rewrite all_block_rename,point_rename,bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma bound_subst P B f : subst_term f (bound P B)=bound (subst_parameters f P) (subst_term f B).
Proof. reflexivity. Qed.
Lemma point_subst P B R W T D E k d i a j b f : subst_formula f (point P B R W T D E k d i a j b)=point (subst_parameters f P) (subst_term f B) (subst_term f R) (subst_term f W) (subst_term f T) (subst_term f D) (subst_term f E) (subst_term f k) (subst_term f d) (subst_term f i) (subst_term f a) (subst_term f j) (subst_term f b).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,ArithmeticIndexOffset.offset_subst,offset_subst;reflexivity. Qed.
Lemma mapped_subst P B R W T D E k d f : subst_formula f (mapped P B R W T D E k d)=mapped (subst_parameters f P) (subst_term f B) (subst_term f R) (subst_term f W) (subst_term f T) (subst_term f D) (subst_term f E) (subst_term f k) (subst_term f d).
Proof. unfold mapped;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition use_map G P B R W T D E k d i a j b
 (HM:derives G (mapped P B R W T D E k d)) (HD:derives G (Le d (source_bound P)))
 (HL:derives G (fact R (Succ B) Lookup [D;i;a]))
 (HI:derives G (ArithmeticIndexOffset.offset k d i j))
 (HA:derives G (offset P k d a b)) : derives G (fact T (Succ W) Lookup [E;j;b]).
Proof.
 assert (Bi:derives G (Le i B)) by (apply reflects;exact (field_bound G R (Succ B) Lookup [D;i;a] 1 HL)).
 assert (Ba:derives G (Le a B)) by (apply reflects;exact (field_bound G R (Succ B) Lookup [D;i;a] 2 HL)).
 assert (BB:derives G (Le B (bound P B))) by (unfold bound;eapply transitive;apply extend_right).
 assert (Bj:derives G (Le j (bound P B))).
 { eapply transitive;[exact (ArithmeticIndexOffsetBinder.output_bound G k d i j HI)|].
   unfold bound;eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact Bi|exact HD]|apply extend_right]. }
 assert (Bb:derives G (Le b (bound P B))) by
  (unfold bound;eapply transitive;[exact (field G P k d a b 3 HA)|apply extend_left]).
 pose (f:=fun z:nat=>match z with 0=>b|1=>j|2=>a|_=>i end).
 assert (HB:forall z,z<4->derives G (Le (f z) (bound P B))).
 { intros [|[|[|[|z]]]] Hz;try lia;[exact Bb|exact Bj|eapply transitive;[exact Ba|exact BB]|eapply transitive;[exact Bi|exact BB]]. }
 pose proof (assigned 4 G (bound P B) _ f HB HM) as H;
 rewrite point_subst,parameters_assign,!assign_up in H;cbn [subst_term f] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HL) HI) HA).
Defined.
End ArithmeticOffsetLookupSyntax.
Print Assumptions ArithmeticOffsetLookupSyntax.use_map.
