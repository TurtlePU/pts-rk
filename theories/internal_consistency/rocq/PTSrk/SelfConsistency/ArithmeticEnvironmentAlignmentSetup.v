(** Alignment uses the same finite table as pointwise maps, with one fixed
    four-field head cover. Both source and destination contexts stay explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentAlignmentProgram ArithmeticEnvironmentAlignmentConstructors.
Module ArithmeticEnvironmentAlignmentSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Definition limit W:=ArithmeticEnvironmentAlignmentProgram.query W W W W.
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit;rewrite ArithmeticEnvironmentAlignmentProgram.query_rename;reflexivity. Qed.
Definition conditions P:=And (ArithmeticEnvironmentMapSetup.conditions P) (Le (limit (worker_bound P)) (map_bound P)).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticEnvironmentMapSetup.conditions_rename,limit_rename;reflexivity. Qed.
Definition core G P (HM:derives G (conditions P)) : derives G (ArithmeticEnvironmentMapSetup.conditions P).
Proof. eapply and_left;exact HM. Defined.
Definition capacity G P (HM:derives G (conditions P)) : derives G (Le (limit (worker_bound P)) (map_bound P)).
Proof. eapply and_right;exact HM. Defined.
Definition aligned P j k E F:=ArithmeticEnvironmentAlignmentProgram.fact (map_table P) (Succ (map_bound P)) j k E F.
Lemma aligned_bounded P j k E F : bounded (aligned P j k E F).
Proof. apply fact_bounded. Qed.
Lemma aligned_rename P j k E F f : rename_formula f (aligned P j k E F)=
 aligned (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold aligned;rewrite ArithmeticEnvironmentAlignmentProgram.fact_rename;reflexivity. Qed.
Lemma aligned_subst P j k E F s : subst_formula s (aligned P j k E F)=
 aligned (subst_parameters s P) (subst_term s j) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. unfold aligned;rewrite ArithmeticEnvironmentAlignmentProgram.fact_subst;reflexivity. Qed.
Definition head_bound G P j k E F (HM:derives G (conditions P)) (BJ:derives G (Le j (worker_bound P)))
 (BK:derives G (Le k (worker_bound P))) (BE:derives G (Le E (worker_bound P))) (BF:derives G (Le F (worker_bound P))) :
 derives G (Le (ArithmeticEnvironmentAlignmentProgram.query j k E F) (map_bound P)).
Proof. eapply transitive;[|exact (capacity G P HM)].
 apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact BJ|];apply pair_monotone;[exact BK|];
 apply pair_monotone;[exact BE|];apply pair_monotone;[exact BF|apply reflexive]. Defined.
Definition base G P k E F v (HM:derives G (conditions P)) (BK:derives G (Le k (worker_bound P)))
 (BE:derives G (Le E (worker_bound P))) (BF:derives G (Le (binary GExtend F v) (worker_bound P)))
 (HP:derives G (mapped P k E F)) : derives G (aligned P Zero k E (binary GExtend F v)).
Proof. eapply ArithmeticEnvironmentAlignmentConstructors.base;[exact (map_model G P (core G P HM))|exact HP|eapply head_bound;[exact HM|apply zero|exact BK|exact BE|exact BF]]. Defined.
Definition step G P j k E F a b (HM:derives G (conditions P)) (BJ:derives G (Le (Succ j) (worker_bound P)))
 (BK:derives G (Le k (worker_bound P)))
 (BE:derives G (Le (binary GExtend E a) (worker_bound P))) (BF:derives G (Le (binary GExtend F b) (worker_bound P)))
 (HP:derives G (aligned P j k E F)) (HS:derives G (shifted P k a b)) :
 derives G (aligned P (Succ j) k (binary GExtend E a) (binary GExtend F b)).
Proof. eapply ArithmeticEnvironmentAlignmentConstructors.step;[exact (map_model G P (core G P HM))|exact HP|exact HS|eapply head_bound;eassumption]. Defined.
End ArithmeticEnvironmentAlignmentSetup.
Print Assumptions ArithmeticEnvironmentAlignmentSetup.base.
Print Assumptions ArithmeticEnvironmentAlignmentSetup.step.
