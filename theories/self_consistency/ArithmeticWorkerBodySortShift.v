(** Transport the literal-support relation through an actual shift at any
    binder cutoff. New variable indices do not introduce sort literals. *)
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
Module ArithmeticWorkerBodySortShift.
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

Definition supported V H t cap:=ArithmeticWorkerBodySortSupport.fact V H cap t.
Definition query t cap:=ArithmeticWorkerBodySortSupport.query cap t.
Definition point W T V H t k u s := Imp (supported V H t s)
 (Imp (fact T (Succ W) Shift [k;t;u]) (Imp (Le (query u s) V) (supported V H u s))).
Definition at_code W T V H t := alls 3 (Add W V)
 (point (up 3 W) (up 3 T) (up 3 V) (up 3 H) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property W T V H := at_code (shift_term W) (shift_term T) (shift_term V) (shift_term H) (Var 0).
Lemma point_bounded W T V H t k u s : bounded (point W T V H t k u s).
Proof. apply bounded_imp;[apply ArithmeticWorkerBodySortSupport.fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply ArithmeticWorkerBodySortSupport.fact_bounded]]]. Qed.
Lemma at_bounded W T V H t : bounded (at_code W T V H t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T V H t k u s f : rename_formula f (point W T V H t k u s)=
 point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H)
 (rename_term f t) (rename_term f k) (rename_term f u) (rename_term f s).
Proof. unfold point,supported,query,ArithmeticWorkerBodySortSupport.query;cbn [rename_formula];rewrite !ArithmeticWorkerBodySortSupport.fact_rename,fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst W T V H t k u s f : subst_formula f (point W T V H t k u s)=
 point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H)
 (subst_term f t) (subst_term f k) (subst_term f u) (subst_term f s).
Proof. unfold point,supported,query,ArithmeticWorkerBodySortSupport.query;cbn [subst_formula];rewrite !ArithmeticWorkerBodySortSupport.fact_subst,fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename W T V H t f : rename_formula f (at_code W T V H t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T V H t f : subst_formula f (at_code W T V H t)=
 at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V H t : inst t (property W T V H)=at_code W T V H t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V H f : rename_formula (lift_rename f) (property W T V H)=
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V H : past (property W T V H)=
 before (property (shift_term W) (shift_term T) (shift_term V) (shift_term H)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T V H t k u s (HA:derives G (at_code W T V H t))
 (HC:derives G (supported V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HQ:derives G (Le (query u s) V)) : derives G (supported V H u s).
Proof.
 pose (a:=fun z=>match z with 0=>s|1=>u|_=>k end).
 assert (HB:forall z,z<3->derives G (Le (a z) (Add W V))).
 { intros [|[|[|z]]] Hz;try lia;unfold a;
   eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [s;t] 0 HC)|apply extend_left|
   apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF)|apply extend_right|
   apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 3 G (Add W V) _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K HC) HF) HQ).
Defined.
Definition prior G W T V H t a k u s (HP:derives G (before (property W T V H) t))
 (HL:derives G (Le (Succ a) t)) (HC:derives G (supported V H a s))
 (HF:derives G (fact T (Succ W) Shift [k;a;u])) (HQ:derives G (Le (query u s) V)) :
 derives G (supported V H u s).
Proof. pose proof (use_row G _ t a HP HL) as K;rewrite property_inst in K;exact (use_at G W T V H a k u s K HC HF HQ). Defined.
Definition transport G V H t s u r (ET:derives G (Eq t u)) (ES:derives G (Eq s r))
 (HF:derives G (supported V H t s)) : derives G (supported V H u r).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF];split;[exact ES|split;[exact ET|exact tt]]. Defined.
Definition query_equal G t s u r (ET:derives G (Eq t u)) (ES:derives G (Eq s r)) : derives G (Eq (query t s) (query u r)).
Proof. eapply (ArithmeticShiftNodesSyntax.query_equal _ _ _ _ _ ES ET). Defined.
Definition query_monotone G t s u r (ET:derives G (Le t u)) (ES:derives G (Le s r)) : derives G (Le (query t s) (query u r)).
Proof. eapply (ArithmeticShiftNodesSyntax.query_monotone _ _ _ _ _ ES ET). Defined.
Definition copy_branch G c W T V H t k u s args
 (EH:head c=invoke Shift args) (EQ:nth 1 args Zero=nth 2 args Zero)
 (HC:derives G (supported V H t s)) :
 branch c G W T (Succ W) (invoke Shift [k;t;u]) (supported V H u s).
Proof.
 pose proof (push (local_count c) W G _ HC) as PC;unfold raise,supported in PC;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PC.
 unfold branch,raise,supported;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 match goal with |-derives ?C _=>pose proof (copied C c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as E end.
 cbn [nth] in E.
 eapply transport;[exact E|apply eq_reflexivity|relax PC].
Defined.
Definition above_branch G W T V H t k u s
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (HC:derives G (supported V H t s)) (HQ:derives G (Le (query u s) V)) :
 branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (supported V H u s).
Proof.
 pose proof (push 4 W G _ MN) as PM;unfold raise in PM;rewrite ArithmeticWorkerBodySortSupport.model_rename in PM.
 pose proof (push 4 W G _ HC) as PC;unfold raise,supported in PC;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PC.
 pose proof (push 4 W G _ HQ) as PQ;unfold raise,query,ArithmeticWorkerBodySortSupport.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map] in PQ.
 unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G) (raise 4 (supported V H u s))).
 unfold raise,supported;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EO end.

 cbn [nth] in EO. eapply transport;[exact EO|apply eq_reflexivity|].
 eapply (ArithmeticWorkerBodySortSupport.leaf _ _ _ true);[relax PM|apply eq_reflexivity|].
 eapply left_equality;[apply query_equal;[apply symmetry;exact EO|apply eq_reflexivity]|relax PQ].
Defined.
Definition node_result G W T V H q t a b x y k s
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H)) (HP:derives G (before (property W T V H) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (fact T (Succ W) Shift [k;a;x])) (FB:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HQ:derives G (Le (query (binary (tag q) x y) s) V))
 (IP:derives G (supported V H (binary (tag q) a b) s)) : derives G (supported V H (binary (tag q) x y) s).
Proof.
 pose proof (ArithmeticWorkerBodySortViews.children _ q _ _ _ _ _ MN IP) as kids.
 eapply ArithmeticWorkerBodySortSupport.node;[exact MN| | |exact HQ].
 - eapply prior;[exact HP|exact DA|eapply and_left;exact kids|exact FA|].
   eapply transitive;[apply query_monotone;[apply forget_successor,first_bound|apply reflexive]|exact HQ].
 - eapply prior;[exact HP|exact DB|eapply and_right;exact kids|exact FB|].
   eapply transitive;[apply query_monotone;[apply forget_successor,second_bound|apply reflexive]|exact HQ].
Defined.
Definition node_branch G W T V H q t k u s
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (HP:derives G (before (property W T V H) t))
 (HC:derives G (supported V H t s)) (HQ:derives G (Le (query u s) V)) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (supported V H u s).
Proof.
 pose proof (push 5 W G _ MN) as PM;unfold raise in PM;rewrite ArithmeticWorkerBodySortSupport.model_rename in PM.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 W G _ HC) as PC;unfold raise,supported in PC;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PC.
 pose proof (push 5 W G _ HQ) as PQ;unfold raise,query,ArithmeticWorkerBodySortSupport.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map] in PQ.
 unfold branch;rewrite local_size;unfold raise,supported;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as EI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FB end.
 rewrite local_size in EI,EO;cbn [nth] in EI,EO.
 eapply transport;[exact EO|apply eq_reflexivity|].
 eapply node_result;[relax PM|relax PP| | |exact FA|exact FB| |].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - eapply left_equality;[apply query_equal;[apply symmetry;exact EO|apply eq_reflexivity]|relax PQ].
 - eapply transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PC].
Defined.
Definition point_step G W T V H t k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (HP:derives G (before (property W T V H) t))
 (HC:derives G (supported V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HQ:derives G (Le (query u s) V)) : derives G (supported V H u s).
Proof.
 eapply checker;[|exact MT|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
 G W T (Succ W) (invoke Shift [k;t;u]) (supported V H u s)).
 split;[exact (copy_branch G shift_sort W T V H t k u s [Var 0;unary TSort (Var 1);unary TSort (Var 1)] eq_refl eq_refl HC)|].
 split;[exact (copy_branch G shift_below W T V H t k u s [Var 0;unary TVar (Var 1);unary TVar (Var 1)] eq_refl eq_refl HC)|].
 split;[eapply above_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|exact tt].
Defined.
Definition at_step G W T V H t
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (HP:derives G (before (property W T V H) t)) : derives G (at_code W T V H t).
Proof.
 pose proof (push 3 (Add W V) G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 (Add W V) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
 pose proof (push 3 (Add W V) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PT|relax PN|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_preserved G W T V H
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H)) : derives G (All (property W T V H)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PT|apply under;exact PN|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T V H)) end;apply here.
Defined.
Definition preserve G W T V H t k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (HC:derives G (supported V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HQ:derives G (Le (query u s) V)) : derives G (supported V H u s).
Proof.
 pose proof (all_elim G _ t (all_preserved G W T V H MT MN)) as K;rewrite property_inst in K.
 exact (use_at G W T V H t k u s K HC HF HQ).
Defined.
Definition bounded_preserve G W T V H B t k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticWorkerBodySortSupport.model V H))
 (HC:derives G (supported V H t s)) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HS:derives G (Le s B)) (HQ:derives G (Le (query W B) V)) : derives G (supported V H u s).
Proof.
 eapply preserve;[exact MT|exact MN|exact HC|exact HF|].
 eapply transitive;[apply query_monotone;[|exact HS]|exact HQ].
 apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF).
Defined.
End ArithmeticWorkerBodySortShift.
Print Assumptions ArithmeticWorkerBodySortShift.preserve.
