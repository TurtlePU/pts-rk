(** Every recursive original source clause constructs a bounded count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkPhase ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport ArithmeticWorkerWorkCompose.
Module ArithmeticWorkerWorkBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport.ArithmeticWorkerWorkTransport.

Definition beta_branch G V X d R T p qs (HL:length qs=arity Apply)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p))
 (HZ:derives G (Le (phase Apply V qs) p))
 (HF:derives G (source_fact V R Apply qs)) :
 branch ArithmeticHereditaryProgram.apply_beta G V X d R (Succ V) (source Apply qs) (result V (limit V) T Apply qs).
Proof.
 pose proof (push 6 V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,limit_rename in PP.
 pose proof (push 6 V G _ HZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ;rewrite phase_rename in PZ.
 pose proof (push 6 V G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.apply_beta X d R (Succ V) (source Apply qs)::context 6 V G)
 (raise 6 (result V (limit V) T Apply qs))).
 unfold raise;rewrite result_rename,limit_rename.
 match goal with |-derives ?C _=>assert (HE:derives C (Eq (source Apply [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]) (up 6 (source Apply qs))))
 by (eapply and_left;apply here) end.
 unfold source,ArithmeticHereditaryProgram.query,up in HE;rewrite invoke_rename in HE.
 match goal with |-derives ?C _=>assert (F:derives C (source_fact (up 6 V) (up 6 R) Apply [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]))
 by (eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact HE|apply under;exact PF]);
 assert (Z:derives C (Le (phase Apply (up 6 V) [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]) (up 6 p)))
 by (eapply left_equality;[apply symmetry;eapply phase_equal;exact HE|apply under;exact PZ]) end.
 match goal with |-derives ?C _=>assert (C0:derives C (source_fact (up 6 V) (up 6 R) Substitute [Var 0;Zero;Var 1;Var 3;Var 4;Var 5]))
 by (exact (recursive_premise C ArithmeticHereditaryProgram.apply_beta X d R (Succ V) (source Apply qs) 0
 (slot Substitute) [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H0:derives C (result (up 6 V) (limit (up 6 V)) (up 6 T) Substitute [Var 0;Zero;Var 1;Var 3;Var 4;Var 5])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Substitute (up 6 p) [Var 0;Zero;Var 1;Var 3;Var 4;Var 5]);
 [reflexivity|apply under;exact PP| |exact C0].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.beta;apply under,variable_bound;lia. }
 eapply (transport _ (up 6 V) (limit (up 6 V)) (up 6 T) Apply [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] (map (fun t=>up 6 t) qs));
 [rewrite length_map,HL;reflexivity|exact HE|].
 eapply (ArithmeticWorkerWorkCompose.beta _ (up 6 V) (up 6 R) (up 6 T) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5));
 [apply under;exact PM| |exact F|exact H0].
 intros [|[|[|[|[|[|i]]]]]] Hi;try lia;apply under,variable_bound;lia.
Defined.

Definition substitution_branch G V X d R T p qs (HL:length qs=arity Substitute)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p))
 (HZ:derives G (Le (phase Substitute V qs) p))
 (HF:derives G (source_fact V R Substitute qs)) :
 branch ArithmeticHereditaryProgram.substitute_form G V X d R (Succ V) (source Substitute qs) (result V (limit V) T Substitute qs).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,limit_rename in PP.
 pose proof (push 7 V G _ HZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ;rewrite phase_rename in PZ.
 pose proof (push 7 V G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.substitute_form X d R (Succ V) (source Substitute qs)::context 7 V G)
 (raise 7 (result V (limit V) T Substitute qs))).
 unfold raise;rewrite result_rename,limit_rename.
 match goal with |-derives ?C _=>assert (HE:derives C (Eq (source Substitute [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) (up 7 (source Substitute qs))))
 by (eapply and_left;apply here) end.
 unfold source,ArithmeticHereditaryProgram.query,up in HE;rewrite invoke_rename in HE.
 match goal with |-derives ?C _=>assert (F:derives C (source_fact (up 7 V) (up 7 R) Substitute [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]))
 by (eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact HE|apply under;exact PF]);
 assert (Z:derives C (Le (phase Substitute (up 7 V) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) (up 7 p)))
 by (eapply left_equality;[apply symmetry;eapply phase_equal;exact HE|apply under;exact PZ]) end.
 match goal with |-derives ?C _=>assert (C0:derives C (source_fact (up 7 V) (up 7 R) Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5]))
 by (exact (recursive_premise C ArithmeticHereditaryProgram.substitute_form X d R (Succ V) (source Substitute qs) 1
 (slot Replace) [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H0:derives C (result (up 7 V) (limit (up 7 V)) (up 7 T) Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 7 p) [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5]);
 [reflexivity|apply under;exact PP| |exact C0].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.specialized. }
 match goal with |-derives ?C _=>assert (HX:derives C (ArithmeticHereditaryFacts.fact (up 7 R) (Succ (up 7 V)) ArithmeticHereditaryProgram.Push [Var 1;Var 2;Var 4;Var 6]))
 by (exact (recursive_premise C ArithmeticHereditaryProgram.substitute_form X d R (Succ V) (source Substitute qs) 0
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _))) end.
 eapply (transport _ (up 7 V) (limit (up 7 V)) (up 7 T) Substitute [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] (map (fun t=>up 7 t) qs));
 [rewrite length_map,HL;reflexivity|exact HE|].
 eapply (ArithmeticWorkerWorkCompose.substitution _ (up 7 V) (up 7 R) (up 7 T) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6));
 [apply under;exact PM| |exact F|exact HX|exact H0].
 intros [|[|[|[|[|[|[|i]]]]]]] Hi;try lia;apply under,variable_bound;lia.
Defined.

Definition binder_pi_branch G V X d R T p qs (HL:length qs=arity Replace)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p))
 (HZ:derives G (Le (phase Replace V qs) p))
 (HF:derives G (source_fact V R Replace qs)) :
 branch (ArithmeticHereditaryProgram.replace_binder TPi) G V X d R (Succ V) (source Replace qs) (result V (limit V) T Replace qs).
Proof.
 pose proof (push 8 V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push 8 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,limit_rename in PP.
 pose proof (push 8 V G _ HZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ;rewrite phase_rename in PZ.
 pose proof (push 8 V G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF.
 unfold branch;change (derives (matrix (ArithmeticHereditaryProgram.replace_binder TPi) X d R (Succ V) (source Replace qs)::context 8 V G)
 (raise 8 (result V (limit V) T Replace qs))).
 unfold raise;rewrite result_rename,limit_rename.
 match goal with |-derives ?C _=>assert (HE:derives C (Eq (source Replace [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]) (up 8 (source Replace qs))))
 by (eapply and_left;apply here) end.
 unfold source,ArithmeticHereditaryProgram.query,up in HE;rewrite invoke_rename in HE.
 match goal with |-derives ?C _=>assert (F:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]))
 by (eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact HE|apply under;exact PF]);
 assert (Z:derives C (Le (phase Replace (up 8 V) [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]) (up 8 p)))
 by (eapply left_equality;[apply symmetry;eapply phase_equal;exact HE|apply under;exact PZ]) end.
 match goal with |-derives ?C _=>assert (C0:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;Var 3;Var 5]))
 by (exact (recursive_premise C (ArithmeticHereditaryProgram.replace_binder TPi) X d R (Succ V) (source Replace qs) 0
 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H0:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;Var 3;Var 5])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 8 p) [Var 0;Var 1;Var 2;Var 3;Var 5]);
 [reflexivity|apply under;exact PP| |exact C0].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.child,first_bound. }
 match goal with |-derives ?C _=>assert (C1:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]))
 by (exact (recursive_premise C (ArithmeticHereditaryProgram.replace_binder TPi) X d R (Succ V) (source Replace qs) 2
 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H1:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 8 p) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]);
 [reflexivity|apply under;exact PP| |exact C1].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.child,second_bound. }
 match goal with |-derives ?C _=>assert (HX:derives C (ArithmeticHereditaryFacts.fact (up 8 R) (Succ (up 8 V)) ArithmeticHereditaryProgram.EnvShift [Var 2;Var 7]))
 by (exact (recursive_premise C (ArithmeticHereditaryProgram.replace_binder TPi) X d R (Succ V) (source Replace qs) 1
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _))) end.
 eapply (transport _ (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] (map (fun t=>up 8 t) qs));
 [rewrite length_map,HL;reflexivity|exact HE|].
 eapply (ArithmeticWorkerWorkCompose.binder_pi _ (up 8 V) (up 8 R) (up 8 T) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7));
 [apply under;exact PM| |exact F|exact HX|exact H0|exact H1].
 intros [|[|[|[|[|[|[|[|i]]]]]]]] Hi;try lia;apply under,variable_bound;lia.
Defined.

Definition binder_lambda_branch G V X d R T p qs (HL:length qs=arity Replace)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p))
 (HZ:derives G (Le (phase Replace V qs) p))
 (HF:derives G (source_fact V R Replace qs)) :
 branch (ArithmeticHereditaryProgram.replace_binder TLam) G V X d R (Succ V) (source Replace qs) (result V (limit V) T Replace qs).
Proof.
 pose proof (push 8 V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push 8 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,limit_rename in PP.
 pose proof (push 8 V G _ HZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ;rewrite phase_rename in PZ.
 pose proof (push 8 V G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF.
 unfold branch;change (derives (matrix (ArithmeticHereditaryProgram.replace_binder TLam) X d R (Succ V) (source Replace qs)::context 8 V G)
 (raise 8 (result V (limit V) T Replace qs))).
 unfold raise;rewrite result_rename,limit_rename.
 match goal with |-derives ?C _=>assert (HE:derives C (Eq (source Replace [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]) (up 8 (source Replace qs))))
 by (eapply and_left;apply here) end.
 unfold source,ArithmeticHereditaryProgram.query,up in HE;rewrite invoke_rename in HE.
 match goal with |-derives ?C _=>assert (F:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]))
 by (eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact HE|apply under;exact PF]);
 assert (Z:derives C (Le (phase Replace (up 8 V) [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]) (up 8 p)))
 by (eapply left_equality;[apply symmetry;eapply phase_equal;exact HE|apply under;exact PZ]) end.
 match goal with |-derives ?C _=>assert (C0:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;Var 3;Var 5]))
 by (exact (recursive_premise C (ArithmeticHereditaryProgram.replace_binder TLam) X d R (Succ V) (source Replace qs) 0
 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H0:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;Var 3;Var 5])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 8 p) [Var 0;Var 1;Var 2;Var 3;Var 5]);
 [reflexivity|apply under;exact PP| |exact C0].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.child,first_bound. }
 match goal with |-derives ?C _=>assert (C1:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]))
 by (exact (recursive_premise C (ArithmeticHereditaryProgram.replace_binder TLam) X d R (Succ V) (source Replace qs) 2
 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H1:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 8 p) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]);
 [reflexivity|apply under;exact PP| |exact C1].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.child,second_bound. }
 match goal with |-derives ?C _=>assert (HX:derives C (ArithmeticHereditaryFacts.fact (up 8 R) (Succ (up 8 V)) ArithmeticHereditaryProgram.EnvShift [Var 2;Var 7]))
 by (exact (recursive_premise C (ArithmeticHereditaryProgram.replace_binder TLam) X d R (Succ V) (source Replace qs) 1
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _))) end.
 eapply (transport _ (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] (map (fun t=>up 8 t) qs));
 [rewrite length_map,HL;reflexivity|exact HE|].
 eapply (ArithmeticWorkerWorkCompose.binder_lambda _ (up 8 V) (up 8 R) (up 8 T) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7));
 [apply under;exact PM| |exact F|exact HX|exact H0|exact H1].
 intros [|[|[|[|[|[|[|[|i]]]]]]]] Hi;try lia;apply under,variable_bound;lia.
Defined.

Definition application_branch G V X d R T p qs (HL:length qs=arity Replace)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p))
 (HZ:derives G (Le (phase Replace V qs) p))
 (HF:derives G (source_fact V R Replace qs)) :
 branch ArithmeticHereditaryProgram.replace_application G V X d R (Succ V) (source Replace qs) (result V (limit V) T Replace qs).
Proof.
 pose proof (push 8 V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push 8 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,limit_rename in PP.
 pose proof (push 8 V G _ HZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ;rewrite phase_rename in PZ.
 pose proof (push 8 V G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.replace_application X d R (Succ V) (source Replace qs)::context 8 V G)
 (raise 8 (result V (limit V) T Replace qs))).
 unfold raise;rewrite result_rename,limit_rename.
 match goal with |-derives ?C _=>assert (HE:derives C (Eq (source Replace [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]) (up 8 (source Replace qs))))
 by (eapply and_left;apply here) end.
 unfold source,ArithmeticHereditaryProgram.query,up in HE;rewrite invoke_rename in HE.
 match goal with |-derives ?C _=>assert (F:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]))
 by (eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact HE|apply under;exact PF]);
 assert (Z:derives C (Le (phase Replace (up 8 V) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]) (up 8 p)))
 by (eapply left_equality;[apply symmetry;eapply phase_equal;exact HE|apply under;exact PZ]) end.
 match goal with |-derives ?C _=>assert (C0:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;Var 3;Var 5]))
 by (exact (recursive_premise C ArithmeticHereditaryProgram.replace_application X d R (Succ V) (source Replace qs) 0
 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H0:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;Var 3;Var 5])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 8 p) [Var 0;Var 1;Var 2;Var 3;Var 5]);
 [reflexivity|apply under;exact PP| |exact C0].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.child,first_bound. }
 match goal with |-derives ?C _=>assert (C1:derives C (source_fact (up 8 V) (up 8 R) Replace [Var 0;Var 1;Var 2;Var 4;Var 6]))
 by (exact (recursive_premise C ArithmeticHereditaryProgram.replace_application X d R (Succ V) (source Replace qs) 1
 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H1:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;Var 4;Var 6])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Replace (up 8 p) [Var 0;Var 1;Var 2;Var 4;Var 6]);
 [reflexivity|apply under;exact PP| |exact C1].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.child,second_bound. }
 match goal with |-derives ?C _=>assert (C2:derives C (source_fact (up 8 V) (up 8 R) Apply [Var 0;Var 1;Var 5;Var 6;Var 7]))
 by (exact (recursive_premise C ArithmeticHereditaryProgram.replace_application X d R (Succ V) (source Replace qs) 2
 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)));
 assert (H2:derives C (result (up 8 V) (limit (up 8 V)) (up 8 T) Apply [Var 0;Var 1;Var 5;Var 6;Var 7])) end.
 { eapply (ArithmeticWorkerWorkSyntax.prior _ _ _ _ _ Apply (up 8 p) [Var 0;Var 1;Var 5;Var 6;Var 7]);
 [reflexivity|apply under;exact PP| |exact C2].
 eapply transitive;[|exact Z];apply ArithmeticWorkerWorkPhase.callback. }
 eapply (transport _ (up 8 V) (limit (up 8 V)) (up 8 T) Replace [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] (map (fun t=>up 8 t) qs));
 [rewrite length_map,HL;reflexivity|exact HE|].
 eapply (ArithmeticWorkerWorkCompose.application _ (up 8 V) (up 8 R) (up 8 T) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7));
 [apply under;exact PM| |exact F|exact H0|exact H1|exact H2].
 intros [|[|[|[|[|[|[|[|i]]]]]]]] Hi;try lia;apply under,variable_bound;lia.
Defined.
End ArithmeticWorkerWorkBranches.
