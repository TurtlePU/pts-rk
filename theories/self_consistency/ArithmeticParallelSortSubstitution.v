(** Ordinary substitution preserves the numeric bound on every literal sort, including under shifted binder arguments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortViews ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodySortShift ArithmeticSubstitutionBinaryConstructors.
Module ArithmeticParallelSortSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Local Notation keep:=ArithmeticWorkerBodySortShift.supported.
Local Notation label:=ArithmeticWorkerBodySortShift.query.
Definition point W T V H s t k a u:=Imp (keep V H t s) (Imp (keep V H a s) (Imp (fact T (Succ W) Substitute [k;a;t;u]) (keep V H u s))).
Definition at_code W T V H s t:=alls 3 W (point (up 3 W) (up 3 T) (up 3 V) (up 3 H) (up 3 s) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property W T V H s:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term H) (shift_term s) (Var 0).
Lemma point_bounded W T V H s t k a u:bounded (point W T V H s t k a u).
Proof. unfold point;repeat first [apply ArithmeticWorkerBodySortSupport.fact_bounded|apply fact_bounded|apply bounded_imp]. Qed.
Lemma point_rename W T V H s t k a u f:rename_formula f (point W T V H s t k a u)=point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f s) (rename_term f t) (rename_term f k) (rename_term f a) (rename_term f u).
Proof. unfold point,ArithmeticWorkerBodySortShift.supported;cbn [rename_formula];rewrite !ArithmeticWorkerBodySortSupport.fact_rename,fact_rename;reflexivity. Qed.
Lemma at_rename W T V H s t f:rename_formula f (at_code W T V H s t)=at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f s) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst W T V H s t k a u f:subst_formula f (point W T V H s t k a u)=point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f s) (subst_term f t) (subst_term f k) (subst_term f a) (subst_term f u).
Proof. unfold point,ArithmeticWorkerBodySortShift.supported;cbn [subst_formula];rewrite !ArithmeticWorkerBodySortSupport.fact_subst,fact_subst;reflexivity. Qed.
Lemma at_subst W T V H s t f:subst_formula f (at_code W T V H s t)=at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f s) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst W T V H s t:inst t (property W T V H s)=at_code W T V H s t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V H s f:rename_formula (lift_rename f) (property W T V H s)=property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f s).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Definition use_at G W T V H s t k a u (P:derives G (at_code W T V H s t)) (I:derives G (keep V H t s)) (A:derives G (keep V H a s)) (F:derives G (fact T (Succ W) Substitute [k;a;t;u])):derives G (keep V H u s).
Proof.
 pose (v:=fun i:nat=>match i with 0=>u|1=>a|_=>k end).
 assert (B:forall i,i<3->derives G (Le (v i) W)).
 {intros [|[|i]] L;apply reflects;first [exact (field_bound _ _ _ _ _ 3 F)|exact (field_bound _ _ _ _ _ 1 F)|exact (field_bound _ _ _ _ _ 0 F)]. }
 pose proof (assigned 3 G W _ v B P) as R;rewrite point_subst,!assign_up in R;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ R I) A) F).
Defined.
Definition prior G W T V H s t z (P:derives G (before (property W T V H s) t)) (B:derives G (Le (Succ z) t)):derives G (at_code W T V H s z).
Proof. pose proof (use_row _ _ _ _ P B) as R;rewrite property_inst in R;exact R. Defined.
Definition linked G q W T V H s a z (M:derives G (model W T (Succ W))) (N:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (B:derives G (Le (label W s) V)) (C:derives G (keep V H a s)) (F:derives G (link q T (Succ W) a z)):derives G (keep V H z s).
Proof. destruct q;cbn [link] in F;[| |eapply ArithmeticWorkerBodySortShift.transport;[exact F|apply eq_reflexivity|exact C]].
 all:eapply ArithmeticWorkerBodySortShift.bounded_preserve;[exact M|exact N|exact C|exact F|apply reflexive|exact B].
Defined.
Definition copy G W T V H s t k a u c args i (EH:head c=invoke Substitute args) (E:nth i args Zero=nth 3 args Zero)
 (A:derives G (keep V H (nth i [k;a;t;u] Zero) s)):
 branch c G W T (Succ W) (invoke Substitute [k;a;t;u]) (keep V H u s).
Proof.
 pose proof (push (local_count c) W G _ A) as P;unfold raise,ArithmeticWorkerBodySortShift.supported in P;rewrite ArithmeticWorkerBodySortSupport.fact_rename in P.
 unfold branch,raise,ArithmeticWorkerBodySortShift.supported;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 eapply ArithmeticWorkerBodySortShift.transport;[|apply eq_reflexivity|apply under;exact P].
 exact (copied _ c T (Succ W) Substitute args [k;a;t;u] i 3 EH E (here _ _)).
Defined.
Definition point_step G W T V H s t k a u (M:derives G (model W T (Succ W))) (N:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (B:derives G (Le (label W s) V)) (P:derives G (before (property W T V H s) t))
 (I:derives G (keep V H t s)) (A:derives G (keep V H a s)) (F:derives G (fact T (Succ W) Substitute [k;a;t;u])):derives G (keep V H u s).
Proof.
 assert (U:derives G (Le (label u s) V)).
 {eapply transitive;[apply ArithmeticWorkerBodySortShift.query_monotone;[apply reflects;exact (field_bound _ _ _ _ _ 3 F)|apply reflexive]|exact B]. }
 eapply checker;[|exact M|eapply and_left;exact F|eapply and_right;exact F].
 split;[exact (copy G W T V H s t k a u subst_sort _ 2 eq_refl eq_refl I)|].
 split;[exact (copy G W T V H s t k a u subst_below _ 2 eq_refl eq_refl I)|].
 split;[exact (copy G W T V H s t k a u subst_selected _ 1 eq_refl eq_refl A)|].
 Local Ltac lift_form len W G F name rew:=pose proof (push len W G _ F) as name;unfold raise in name;rewrite rew in name.
 Local Ltac lift_room len W G B name:=pose proof (push len W G _ B) as name;unfold raise,ArithmeticWorkerBodySortShift.query,ArithmeticWorkerBodySortSupport.query in name;cbn [rename_formula] in name;rewrite invoke_rename in name;cbn [map] in name.
 Local Ltac equal_at k a t u c args i name :=match goal with |-derives (?M::?J) _=>pose proof (argument _ c _ _ Substitute args [k;a;t;u] i eq_refl (here J M)) as name;cbn [nth] in name end.
 split.
 {lift_form 5 W G N PN ArithmeticWorkerBodySortSupport.model_rename;lift_room 5 W G U PU.
 unfold branch,raise,ArithmeticWorkerBodySortShift.supported;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 equal_at k a t u subst_above [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] 3 EO.
 eapply ArithmeticWorkerBodySortShift.transport;[exact EO|apply eq_reflexivity|].
 eapply (ArithmeticWorkerBodySortSupport.leaf _ _ _ true);[apply under;exact PN|apply eq_reflexivity|].
 eapply left_equality;[apply ArithmeticWorkerBodySortShift.query_equal;[apply symmetry;exact EO|apply eq_reflexivity]|apply under;exact PU]. }
 Local Ltac node G W T V H s t k a u M N B P I A U q :=
 let c:=constr:(ArithmeticSubstitutionBinaryConstructors.clause q) in let len:=constr:(local_count c) in
 let PM:=fresh in lift_form len W G M PM model_rename;
 let PN:=fresh in lift_form len W G N PN ArithmeticWorkerBodySortSupport.model_rename;
 let PB:=fresh in lift_room len W G B PB;let PU:=fresh in lift_room len W G U PU;
 let PP:=fresh in pose proof (push len W G _ P) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP;
 let PI:=fresh in pose proof (push len W G _ I) as PI;unfold raise,ArithmeticWorkerBodySortShift.supported in PI;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PI;
 let PA:=fresh in pose proof (push len W G _ A) as PA;unfold raise,ArithmeticWorkerBodySortShift.supported in PA;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PA;
 unfold branch,raise,ArithmeticWorkerBodySortShift.supported;rewrite ArithmeticWorkerBodySortSupport.fact_rename;
 let args:=constr:([Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]) in
 let EA:=fresh in equal_at k a t u c args 1 EA;let EI:=fresh in equal_at k a t u c args 2 EI;let EO:=fresh in equal_at k a t u c args 3 EO;
 match goal with |-derives (?Z::?J) _=>
 let IL:=fresh in pose proof (ArithmeticWorkerBodySortViews.children _ q _ _ _ _ _ (under J Z _ PN)
 (ArithmeticWorkerBodySortShift.transport _ _ _ _ _ _ _ (symmetry _ _ _ EI) (eq_reflexivity _ _) (under J Z _ PI))) as IL;
 let AK:=fresh in pose proof (ArithmeticWorkerBodySortShift.transport _ _ _ _ _ _ _ (symmetry _ _ _ EA) (eq_reflexivity _ _) (under J Z _ PA)) as AK;
 let L:=fresh in pose proof (ArithmeticSubstitutionBinaryConstructors.link_premise _ q T (Succ W) _ (here J Z)) as L;
 let LL:=fresh in pose proof (linked _ q _ _ _ _ _ _ _ (under J Z _ PM) (under J Z _ PN) (under J Z _ PB) AK L) as LL;
 eapply ArithmeticWorkerBodySortShift.transport;[exact EO|apply eq_reflexivity|];eapply ArithmeticWorkerBodySortSupport.node;[apply under;exact PN|
 eapply use_at;[eapply prior;[apply under;exact PP|eapply right_equality;[exact EI|apply first_bound]]|eapply and_left;exact IL|exact AK|exact (ArithmeticSubstitutionBinaryConstructors.first_premise _ q T (Succ W) _ (here J Z))]|
 eapply use_at;[eapply prior;[apply under;exact PP|eapply right_equality;[exact EI|apply second_bound]]|eapply and_right;exact IL|exact LL|exact (ArithmeticSubstitutionBinaryConstructors.second_premise _ q T (Succ W) _ (here J Z))]|
 eapply left_equality;[apply ArithmeticWorkerBodySortShift.query_equal;[apply symmetry;exact EO|apply eq_reflexivity]|apply under;exact PU]] end.
 split;[node G W T V H s t k a u M N B P I A U PiNode|].
 split;[node G W T V H s t k a u M N B P I A U LamNode|].
 split;[node G W T V H s t k a u M N B P I A U AppNode|exact tt].
Defined.
Definition at_step G W T V H s t (M:derives G (model W T (Succ W))) (N:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (B:derives G (Le (label W s) V)) (P:derives G (before (property W T V H s) t)):derives G (at_code W T V H s t).
Proof.
 pose proof (push 3 W G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 W G _ N) as PN;unfold raise in PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
 pose proof (push 3 W G _ B) as PB;unfold raise,ArithmeticWorkerBodySortShift.query,ArithmeticWorkerBodySortSupport.query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB.
 pose proof (push 3 W G _ P) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro;eapply point_step;[relax PM|relax PN|relax PB|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Theorem preserve G W T V H s t k a u (M:derives G (model W T (Succ W))) (N:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (B:derives G (Le (label W s) V)) (I:derives G (keep V H t s)) (A:derives G (keep V H a s)) (F:derives G (fact T (Succ W) Substitute [k;a;t;u])):derives G (keep V H u s).
Proof.
 assert (J:derives G (All (property W T V H s))).
 {apply ArithmeticStrongInduction.course_of_values;[apply alls_bounded,point_bounded|].
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite model_rename in PM;pose proof (renaming _ _ Datatypes.S N) as PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S B) as PB;unfold ArithmeticWorkerBodySortShift.query,ArithmeticWorkerBodySortSupport.query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PN|apply under;exact PB|unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;apply here]. }
 pose proof (all_elim _ _ t J) as X;rewrite property_inst in X;exact (use_at _ _ _ _ _ _ _ _ _ _ X I A F).
Qed.
End ArithmeticParallelSortSubstitution.
Print Assumptions ArithmeticParallelSortSubstitution.preserve.
