(** Construct the two actual finite tables for standard identity. Original
    scope is the sole term-admission premise; no normal form is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardIdentity.
Module ArithmeticStandardIdentityModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticStandardBounds.ArithmeticStandardBounds.
Definition storage W:=capacity (Succ (limit W)).
Definition point W R m n t H S:=And (ArithmeticHeadPathProgram.model (limit W) R m H)
 (And (ArithmeticStandardProgram.model (limit W) H (Succ (limit W)) S)
 (ArithmeticStandardProgram.fact (limit W) S n t Zero t)).
Definition package W R m n t:=exists_block 2 (storage W)
 (point (up 2 W) (up 2 R) (up 2 m) (up 2 n) (up 2 t) (Var 1) (Var 0)).
Lemma storage_rename W f : rename_term f (storage W)=storage (rename_term f W).
Proof. unfold storage,capacity;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma storage_subst W f : subst_term f (storage W)=storage (subst_term f W).
Proof. unfold storage,capacity;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Lemma point_bounded W R m n t H S : bounded (point W R m n t H S).
Proof. apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|apply bounded_and;
 [apply ArithmeticStandardProgram.model_bounded|apply ArithmeticStandardProgram.fact_bounded]]. Qed.
Lemma package_bounded W R m n t : bounded (package W R m n t).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename W R m n t H S f : rename_formula f (point W R m n t H S)=
 point (rename_term f W) (rename_term f R) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f H) (rename_term f S).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,ArithmeticStandardProgram.fact_rename;
 cbn [rename_term];rewrite !limit_rename;reflexivity. Qed.
Lemma point_subst W R m n t H S f : subst_formula f (point W R m n t H S)=
 point (subst_term f W) (subst_term f R) (subst_term f m) (subst_term f n) (subst_term f t) (subst_term f H) (subst_term f S).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.model_subst,ArithmeticStandardProgram.model_subst,ArithmeticStandardProgram.fact_subst;
 cbn [subst_term];rewrite !limit_subst;reflexivity. Qed.
Lemma package_rename W R m n t f : rename_formula f (package W R m n t)=
 package (rename_term f W) (rename_term f R) (rename_term f m) (rename_term f n) (rename_term f t).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst W R m n t f : subst_formula f (package W R m n t)=
 package (subst_term f W) (subst_term f R) (subst_term f m) (subst_term f n) (subst_term f t).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G W R m n t H S (BH:derives G (Le H (storage W))) (BS:derives G (Le S (storage W)))
 (HM:derives G (point W R m n t H S)) : derives G (package W R m n t).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>S|_=>H end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HM.
Defined.
Definition after_head G W T R m n t H
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact T (Succ W) Scope [n;t]))
 (MH:derives G (ArithmeticHeadPathProgram.model (limit W) R m H))
 (BH:derives G (Le H (storage W))) : derives G (package W R m n t).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [rename_term map] in PF.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename,limit_rename in PH.
 pose proof (renaming _ _ Datatypes.S BH) as PB;cbn [rename_formula] in PB;rewrite storage_rename in PB.
 pose proof (ArithmeticStandardProgram.exists_model G (limit W) H (Succ (limit W))) as HE.
 unfold BEx,shift_term,capacity in HE;cbn [rename_term] in HE;rewrite limit_rename in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce;[apply under;exact PB|eapply and_left;apply here|].
 apply and_intro;[apply under;exact PH|apply and_intro;[eapply and_right;apply here|]].
 eapply ArithmeticStandardIdentity.identity;
 [apply under;exact PT|apply under;exact PH|eapply and_right;apply here|apply reflexive|apply reflexive|apply under;exact PF].
Defined.
Definition construct G W T R m n t
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (package W R m n t).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [rename_term map] in PF.
 pose proof (ArithmeticHeadPathProgram.exists_model G (limit W) R m) as HE.
 unfold BEx,shift_term,capacity in HE;cbn [rename_term] in HE;rewrite limit_rename in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply after_head;[apply under;exact PT|apply under;exact PF|eapply and_right;apply here|eapply and_left;apply here].
Defined.
End ArithmeticStandardIdentityModels.
Print Assumptions ArithmeticStandardIdentityModels.construct.
