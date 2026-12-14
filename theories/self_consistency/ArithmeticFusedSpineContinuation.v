(** Each computed rank-one result can be called at every typed, normal
    argument to its actual lambda annotation. The output itself determines
    the next dependent codomain and constructs the next reset certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping ArithmeticGroundHornSyntax ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup
 ArithmeticTypedLiftSetup ArithmeticTypedProductGrades ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedZeroFrameWitnesses ArithmeticFusedSpineCertificate
 ArithmeticFusedSpineClassifier ArithmeticFusedRankOneBeta ArithmeticFusedWorkerStep.
Module ArithmeticFusedSpineContinuation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation born:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation ren:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation sub:=ArithmeticTypedSingleSetup.subst_parameters.
Local Abbreviation upH:=ArithmeticTypedSingleSetup.up_parameters.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation state:=ArithmeticFusedSpineCertificate.state.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation graded:=ArithmeticFusedSpineClassifier.graded.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Lemma state_sub H n D A t X Z u f:subst_formula f (state H n D A t X Z u)=state (sub f H)(st f n)(st f D)(st f A)(st f t)(st f X)(st f Z)(st f u).
Proof. unfold state;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticFusedSpineCertificate.point_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold upH,sub,ren;rewrite !ArithmeticTypedSingleSetup.map_parameters_compose;f_equal;f_equal;apply ArithmeticTypedSingleSetup.map_parameters_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Definition answer H n D A t u V Z:=And (Eq V (pi A Z)) (state H n D A t A Z u).
Definition binder H n D A t u V:=BEx (normal_bound (src H)) (answer (ren Datatypes.S H)(shift_term n)(shift_term D)(shift_term A)(shift_term t)(shift_term u)(shift_term V)(Var 0)).
Definition ask H n D x V A t u:=Imp (Eq x (lam A t)) (Imp (typing (src H) n D u A) (Imp (nf (src H) n u) (binder H n D A t u V))).
Definition offers H n D x V:=alls 3 (normal_bound (src H)) (ask (upH 3 H)(up 3 n)(up 3 D)(up 3 x)(up 3 V)(Var 2)(Var 1)(Var 0)).
Lemma answer_ren H n D A t u V Z f:rename_formula f (answer H n D A t u V Z)=answer (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f u)(rn f V)(rn f Z).
Proof. unfold answer;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSpineCertificate.state_ren;reflexivity. Qed.
Lemma binder_ren H n D A t u V f:rename_formula f (binder H n D A t u V)=binder (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f u)(rn f V).
Proof. unfold binder,BEx;cbn [rename_formula rename_term];rewrite answer_ren,!ArithmeticFormulaActions.rename_shift.
 unfold ren;rewrite !ArithmeticTypedSingleSetup.map_parameters_compose;f_equal;f_equal;f_equal;apply ArithmeticTypedSingleSetup.map_parameters_ext;intro z;apply ArithmeticFormulaActions.rename_shift. Qed.
Definition at_fields G H n D A t u V Z a i b j (M:derives G (md H)) (T:derives G (typing (src H) n D (lam A t) V))
 (N:derives G (nf (src H) n (lam A t))) (TU:derives G (typing (src H) n D u A)) (NU:derives G (nf (src H) n u))
 (F:derives G (ArithmeticWorkerBodyParallelResetGrade.fields (src H) n D A t V one Z a i b j)):derives G (answer H n D A t u V Z).
Proof.
 assert (eq:derives G (Eq V (pi A Z))) by (get F).
 apply and_intro;[exact eq|eapply (ArithmeticFusedSpineCertificate.put _ H n D A t A Z u a i b j)].
 - constructor;[exact M|eapply ArithmeticFactTransport.transport;[|exact T];eqs|exact N|exact TU|exact NU].
 - apply and_intro;apply and_intro;get F.
 - apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact (ltac:(get F):derives G (ArithmeticTypedProductGrades.bounds i j one)).
 - eapply and_right;exact (ltac:(get F):derives G (ArithmeticTypedProductGrades.bounds i j one)).
Qed.
Definition wrap G H n D A t u V Z (B:derives G (Le Z (normal_bound (src H)))) (K:derives G (answer H n D A t u V Z)):derives G (binder H n D A t u V).
Proof. apply (ex_intro _ _ Z);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticEquality.instantiate_shift_term;apply and_intro;[exact B|].
 unfold answer;cbn [subst_formula];rewrite state_sub,ArithmeticTypedSingleSetup.parameters_inst,ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticEquality.instantiate_shift_term;exact K.
Qed.
Definition reply G H n D x V A t u (M:derives G (md H)) (T:derives G (typing (src H) n D x V)) (N:derives G (nf (src H) n x))
 (CL:derives G (classified (src H) one n D V)) (E:derives G (Eq x (lam A t))) (TU:derives G (typing (src H) n D u A)) (NU:derives G (nf (src H) n u)):
 derives G (binder H n D A t u V).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ M)) as mq.
 assert (ty:derives G (typing (src H) n D (lam A t) V)) by (eapply ArithmeticFactTransport.transport;[|exact T];eqs).
 assert (no:derives G (nf (src H) n (lam A t))) by (eapply ArithmeticFactTransport.transport;[|exact N];eqs).
 pose proof (ArithmeticWorkerBodyParallelResetGrade.graded _ _ n D A t V one mq no ty CL) as ff.
 eapply (eliminate 5 (normal_bound (src H)));[|exact ff];unfold raise;rewrite binder_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound (src H)) G A0) end.
 eapply (wrap _ _ _ _ _ _ _ _ (Var 4));[apply under;exact (ArithmeticClauseAssignments.variable_bound 5 (normal_bound (src H)) G 4 ltac:(lia))|].
 eapply (at_fields _ _ _ _ _ _ _ _ _ (Var 3)(Var 2)(Var 1)(Var 0)).
 - pose proof (mv _ M) as z;rewrite ArithmeticTypedSingleSetup.conditions_rename in z;exact z.
 - pose proof (mv _ ty) as z;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - pose proof (mv _ no) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - pose proof (mv _ TU) as z;rewrite typing_rename in z;exact z.
 - pose proof (mv _ NU) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - apply here.
Qed.
Definition all_calls G H n D x V (M:derives G (md H)) (T:derives G (typing (src H) n D x V)) (N:derives G (nf (src H) n x))
 (CL:derives G (classified (src H) one n D V)):derives G (offers H n D x V).
Proof.
 pose (B:=normal_bound (src H));apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 match goal with |-derives (?A0::?B0::?C0::?ctx) _=>assert (mv:ArithmeticFusedZeroFrameWitnesses.move G (A0::B0::C0::ctx) (fun i=>3+i)) by (intros Z HZ;do 3 apply under;exact (push 3 B G Z HZ)) end.
 eapply (reply _ (upH 3 H) (up 3 n)(up 3 D)(up 3 x)(up 3 V)(Var 2)(Var 1)(Var 0)).
 - pose proof (mv _ M) as z;rewrite ArithmeticTypedSingleSetup.conditions_rename in z;exact z.
 - pose proof (mv _ T) as z;rewrite typing_rename in z;exact z.
 - pose proof (mv _ N) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - pose proof (mv _ CL) as z;rewrite classified_rename in z;exact z.
 - apply under,under,here.
 - apply under,here.
 - apply here.
Qed.
Definition output H n D A t Z u:=exists_block 2 (ArithmeticFusedRankOneBeta.output n t Z u)
 (And (graded (up_parameters 2 (src H))(up 2 n)(up 2 D)(up 2 A)(up 2 t)(up 2 Z)(up 2 u)(Var 1)(Var 0))
 (offers (upH 2 H)(up 2 n)(up 2 D)(Var 1)(Var 0))).
Theorem run G O H n D A t X Z u (M:derives G (md O)) (N:derives G (md H))
 (Pay:derives G (ArithmeticFusedRankOneBeta.room (born O)(dst O)(src H) n D A t X Z u)) (F:derives G (state O n D A t X Z u)):derives G (output H n D A t Z u).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ N)) as mj.
 pose (B:=ArithmeticFusedRankOneBeta.output n t Z u);unfold output;eapply (ArithmeticBoundedBlockMapping.map_block 2 B);
 [|exact (ArithmeticFusedSpineClassifier.complete _ _ _ _ _ _ _ _ _ _ M mj Pay F)].
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G A0);pose proof (here ctx A0) as h end.
 apply and_intro;[exact h|eapply all_calls;[pose proof (mv _ N) as z;rewrite ArithmeticTypedSingleSetup.conditions_rename in z;exact z| | |get h]].
 all:pose proof (and_left _ _ _ h) as v;get v.
Qed.
End ArithmeticFusedSpineContinuation.
Print Assumptions ArithmeticFusedSpineContinuation.run.
