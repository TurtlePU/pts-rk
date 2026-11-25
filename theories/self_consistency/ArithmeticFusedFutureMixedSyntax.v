(** When the second cutoff lies inside the gap inserted by the first offset, both offsets combine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds.
Module ArithmeticFusedFutureMixedSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Local Abbreviation sc P n t:=(fact (syntax_table P) (Succ (offset_bound P)) Scope [n;t]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition edges P t i k d e u v z:=And (Le i k) (And (Le k (Add i d)) (And (renamed P i d t u)
 (And (renamed P k e u v) (renamed P i (Add d e) t z)))).
Definition point P t n i k d e u v z:=Imp (sc P n t) (Imp (edges P t i k d e u v z) (Eq v z)).
Definition at_code P t:=alls 8 (offset_bound P) (point (up_parameters 8 P) (up 8 t) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma at_bounded P t:bounded (at_code P t).
Proof. apply alls_bounded;unfold point,edges,renamed;repeat first [apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp|apply bounded_and|constructor]. Qed.
Lemma edges_ren P t i k d e u v z f:rename_formula f (edges P t i k d e u v z)=edges (rename_parameters f P) (rename_term f t) (rename_term f i) (rename_term f k) (rename_term f d) (rename_term f e) (rename_term f u) (rename_term f v) (rename_term f z).
Proof. unfold edges;cbn [rename_formula];rewrite !renamed_rename;reflexivity. Qed.
Lemma edges_sub P t i k d e u v z f:subst_formula f (edges P t i k d e u v z)=edges (subst_parameters f P) (subst_term f t) (subst_term f i) (subst_term f k) (subst_term f d) (subst_term f e) (subst_term f u) (subst_term f v) (subst_term f z).
Proof. unfold edges;cbn [subst_formula];rewrite !renamed_subst;reflexivity. Qed.
Lemma point_ren P t n i k d e u v z f:rename_formula f (point P t n i k d e u v z)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f i) (rename_term f k) (rename_term f d) (rename_term f e) (rename_term f u) (rename_term f v) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,edges_ren;reflexivity. Qed.
Lemma point_sub P t n i k d e u v z f:subst_formula f (point P t n i k d e u v z)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f i) (subst_term f k) (subst_term f d) (subst_term f e) (subst_term f u) (subst_term f v) (subst_term f z).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,edges_sub;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_ren,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

Definition use_at G P t n i k d e u v z (p:derives G (at_code P t)) (c:derives G (sc P n t)) (h:derives G (edges P t i k d e u v z)):derives G (Eq v z).
Proof. pose (a:=fun j=>match j with 0=>z|1=>v|2=>u|3=>e|4=>d|5=>k|6=>i|_=>n end).
 assert (fits:forall j,j<8->derives G (Le (a j) (offset_bound P))).
 { intros [|[|[|[|[|[|[|[|j]]]]]]]] small;cbn [a];try lia;apply reflects.
   all: first [exact (field_bound G _ _ Scope [n;t] 0 c)|exact (field_bound G _ _ Shift [i;d;t;u] 0 ltac:(field h))|exact (field_bound G _ _ Shift [i;d;t;u] 1 ltac:(field h))|
     exact (field_bound G _ _ Shift [i;d;t;u] 3 ltac:(field h))|exact (field_bound G _ _ Shift [k;e;u;v] 0 ltac:(field h))|exact (field_bound G _ _ Shift [k;e;u;v] 1 ltac:(field h))|
     exact (field_bound G _ _ Shift [k;e;u;v] 3 ltac:(field h))|exact (field_bound G _ _ Shift [i;Add d e;t;z] 3 ltac:(field h))]. }
 pose proof (assigned 8 G _ _ a fits p) as r;rewrite point_sub,parameters_assign,assign_up in r;exact (imp_elim _ _ _ (imp_elim _ _ _ r c) h).
Defined.
End ArithmeticFusedFutureMixedSyntax.
Print Assumptions ArithmeticFusedFutureMixedSyntax.use_at.
