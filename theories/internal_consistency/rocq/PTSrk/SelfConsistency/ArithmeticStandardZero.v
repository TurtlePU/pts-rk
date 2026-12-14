(** Zero counted standard reduction is identity, for arbitrary accepted raw
    codes. The proof is bounded induction on the literal target term code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticHornProofs
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticStandardProgram ArithmeticStandardZeroSyntax.
Module ArithmeticStandardZero.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornProofs.ArithmeticHornProofs ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticStandardProgram.ArithmeticStandardProgram ArithmeticStandardZeroSyntax.ArithmeticStandardZeroSyntax.
Lemma leaf_size tag : local_count (body (leaf tag))=4.
Proof. destruct tag;reflexivity. Qed.
Lemma binary_size tag binder : local_count (body (binary_rule tag binder))=9.
Proof. destruct tag,binder;reflexivity. Qed.
Definition sum_zero G x y (HE:derives G (Eq (Add x y) Zero)) : derives G (And (Eq x Zero) (Eq y Zero)).
Proof.
 apply and_intro;eapply forward;[apply arithmetic,order_zero| |apply arithmetic,order_zero|];
 eapply right_equality;[exact HE|apply extend_right|exact HE|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition leaf_branch G V H W T m S tag n t u
 (MH:derives G (ArithmeticHeadPathProgram.model W T m H)) :
 branch (leaf tag) G V H (Succ W) S (Succ V) (query n t Zero u) (Eq t u).
Proof.
 pose proof (push 4 V G _ MH) as PM;unfold raise in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM.
 unfold branch;rewrite leaf_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf tag) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;Zero;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C (leaf tag) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;Zero;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C (leaf tag) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;Zero;u] 2 eq_refl (here _ _)) as HC;
 pose proof (argument C (leaf tag) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;Zero;u] 3 eq_refl (here _ _)) as HU;
 pose proof (external_premise C (leaf tag) H (Succ W) S (Succ V) (query n t Zero u) 0 Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite leaf_size in HN,HT,HC,HU,PATH.
 eapply ArithmeticHeadPathZero.identity;[apply under;exact PM|].
 eapply transport;[|exact PATH].
 split;[exact HN|split;[exact HT|split;[exact HC|split;[exact HU|exact tt]]]].
Defined.
Definition binary_branch G V H W T m S tag binder n t u
 (MH:derives G (ArithmeticHeadPathProgram.model W T m H))
 (HP:derives G (before (property V S) u)) :
 branch (binary_rule tag binder) G V H (Succ W) S (Succ V) (query n t Zero u) (Eq t u).
Proof.
 pose proof (push 9 V G _ MH) as PM;unfold raise in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM.
 pose proof (push 9 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite binary_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_rule tag binder) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary tag (Var 7) (Var 8)] [n;t;Zero;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C (binary_rule tag binder) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary tag (Var 7) (Var 8)] [n;t;Zero;u] 2 eq_refl (here _ _)) as HC;
 pose proof (argument C (binary_rule tag binder) H (Succ W) S (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary tag (Var 7) (Var 8)] [n;t;Zero;u] 3 eq_refl (here _ _)) as HU;
 pose proof (recursive_premise C (binary_rule tag binder) H (Succ W) S (Succ V) (query n t Zero u) 0 Context
 [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (binary_rule tag binder) H (Succ W) S (Succ V) (query n t Zero u) 1 Context
 [if binder then Succ (Var 0) else Var 0;Var 6;Var 4;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as RIGHT;
 pose proof (external_premise C (binary_rule tag binder) H (Succ W) S (Succ V) (query n t Zero u) 0 Context
 [Var 0;Var 1;Var 2;binary tag (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite binary_size in HT,HC,HU,LEFT,RIGHT,PATH.
 pose proof (sum_zero _ _ _ HC) as Houter;pose proof (sum_zero _ _ _ (and_right _ _ _ Houter)) as Hinner.
 match goal with |-derives ?C _=>assert (HEAD:derives C (Eq (Var 1) (binary tag (Var 5) (Var 6)))) end.
 { eapply ArithmeticHeadPathZero.identity;[apply under;exact PM|].
   eapply transport;[|exact PATH].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact Houter|split;[apply eq_reflexivity|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (EL:derives C (Eq (Var 5) (Var 7))) end.
 { eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HU|apply first_bound]]|].
   eapply transport;[|exact LEFT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact Hinner|split;[apply eq_reflexivity|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (ER:derives C (Eq (Var 6) (Var 8))) end.
 { eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HU|apply second_bound]]|].
   eapply transport;[|exact RIGHT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_right;exact Hinner|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply transitivity;[apply symmetry;exact HT|].
 eapply transitivity;[exact HEAD|].
 eapply transitivity;[apply binary_equal;[exact EL|exact ER]|exact HU].
Defined.
Definition point_step G V H W T m S n t u
 (MH:derives G (ArithmeticHeadPathProgram.model W T m H))
 (MS:derives G (model V H (Succ W) S))
 (HP:derives G (before (property V S) u))
 (HF:derives G (fact V S n t Zero u)) : derives G (Eq t u).
Proof.
 eapply cases;[|exact MS|exact HF].
 split;[apply leaf_branch with (T:=T) (m:=m);exact MH|].
 split;[apply leaf_branch with (T:=T) (m:=m);exact MH|].
 split;[apply binary_branch with (T:=T) (m:=m);assumption|].
 split;[apply binary_branch with (T:=T) (m:=m);assumption|].
 split;[apply binary_branch with (T:=T) (m:=m);assumption|exact tt].
Defined.
Definition at_step G V H W T m S u
 (MH:derives G (ArithmeticHeadPathProgram.model W T m H))
 (MS:derives G (model V H (Succ W) S))
 (HP:derives G (before (property V S) u)) : derives G (at_code V S u).
Proof.
 pose proof (push 2 V G _ MH) as PM;unfold raise in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM.
 pose proof (push 2 V G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply point_step;[relax PM|relax PS|relax PP|apply here].
Defined.
Definition all_identity G V H W T m S
 (MH:derives G (ArithmeticHeadPathProgram.model W T m H))
 (MS:derives G (model V H (Succ W) S)) : derives G (All (property V S)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MH) as PM;rewrite ArithmeticHeadPathProgram.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PM|apply under;exact PS|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V S)) end;apply here.
Defined.
Definition identity G V H W T m S n t u
 (MH:derives G (ArithmeticHeadPathProgram.model W T m H))
 (MS:derives G (model V H (Succ W) S))
 (HF:derives G (fact V S n t Zero u)) : derives G (Eq t u).
Proof.
 pose proof (all_elim G _ u (all_identity G V H W T m S MH MS)) as K;rewrite property_inst in K.
 exact (use_at G V S u n t K HF).
Defined.
End ArithmeticStandardZero.
Print Assumptions ArithmeticStandardZero.all_identity.
Print Assumptions ArithmeticStandardZero.identity.
