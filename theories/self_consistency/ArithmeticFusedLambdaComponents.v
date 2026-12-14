(** A normal ORIGINAL lambda exposes its original domain/codomain sorts and
    body without assuming a sort for its whole product classifier. Their
    numerical rank bounds can subsequently be recovered in the larger target. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable
 ArithmeticArgumentPruning ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticFusedZeroHead ArithmeticNormalReadIdentity ArithmeticFactTransport.
Module ArithmeticFusedLambdaComponents.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Definition fields O k C ann body B Cod a av b bv:=And (Eq B (pi ann Cod))
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C ann (sort a))
 (And (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Natural [a;av])
 (And (ArithmeticTypedEnvironmentSyntax.typing O (Succ k) (ext C ann) Cod (sort b))
 (And (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Natural [b;bv])
 (And (ArithmeticTypedEnvironmentSyntax.typing O (Succ k) (ext C ann) body Cod)
 (And (ArithmeticHereditaryNormalSyntax.normal O (Succ k) Cod) (ArithmeticHereditaryNormalSyntax.normal O (Succ k) body))))))).
Definition result O k C ann body B:=exists_block 5 (normal_bound O)
 (fields (up_parameters 5 O) (up 5 k) (up 5 C) (up 5 ann) (up 5 body) (up 5 B) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma fields_ren O k C ann body B Cod a av b bv f:rename_formula f (fields O k C ann body B Cod a av b bv)=fields
 (rename_parameters f O) (rename_term f k) (rename_term f C) (rename_term f ann) (rename_term f body) (rename_term f B) (rename_term f Cod) (rename_term f a) (rename_term f av) (rename_term f b) (rename_term f bv).
Proof. unfold fields;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticCheckerFacts.fact_rename,
 !ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma result_ren O k C ann body B f:rename_formula f (result O k C ann body B)=result (rename_parameters f O) (rename_term f k) (rename_term f C) (rename_term f ann) (rename_term f body) (rename_term f B).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma fields_sub O k C ann body B Cod a av b bv f:subst_formula f (fields O k C ann body B Cod a av b bv)=fields
 (subst_parameters f O) (subst_term f k) (subst_term f C) (subst_term f ann) (subst_term f body) (subst_term f B) (subst_term f Cod) (subst_term f a) (subst_term f av) (subst_term f b) (subst_term f bv).
Proof. unfold fields;cbn [subst_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst,
 !ArithmeticHereditaryNormalSyntax.normal_subst,!ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma result_sub O k C ann body B f:subst_formula f (result O k C ann body B)=result (subst_parameters f O) (subst_term f k) (subst_term f C) (subst_term f ann) (subst_term f body) (subst_term f B).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,fields_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma result_bounded O k C ann body B:bounded (result O k C ann body B).
Proof. unfold result;apply exists_bounded;unfold fields;repeat first [apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply bounded_and|constructor]. Qed.
Definition introduce G O k C ann body B Cod a av b bv
 (BD:forall j,j<5->derives G (Le (nth j [bv;b;av;a;Cod] Zero) (normal_bound O)))
 (F:derives G (fields O k C ann body B Cod a av b bv)):derives G (result O k C ann body B).
Proof. unfold result;eapply (ArithmeticWitnessAssignments.witnesses G 5 (normal_bound O) _ (fun j=>nth j [bv;b;av;a;Cod] Zero));[exact BD|].
 rewrite fields_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact F. Defined.
Definition expose G O k C ann body B (M:derives G (conditions O))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C (lam ann body) B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k (lam ann body))):
 derives G (result O k C ann body B).
Proof.
 pose (W:=normal_bound O);pose (R:=syntax_table O);pose (d:=Succ (syntax_bound O));pose (T:=normal_table O).
 pose proof (ArithmeticFusedZeroHead.children G O ArithmeticBinaryConstructors.LamNode k ann body M NF) as kids.
 pose proof (and_left _ _ _ kids) as na;change (derives G (ArithmeticHereditaryNormalSyntax.normal O k ann)) in na.
 pose proof (and_right _ _ _ kids) as nb;change (derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) body)) in nb.
 pose proof (push 11 W G _ na) as pn;unfold raise in pn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in pn.
 pose proof (push 11 W G _ nb) as pb;unfold raise in pb;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in pb.
 pose proof (push 11 W G _ M) as pm;unfold raise in pm;rewrite conditions_rename in pm.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TLam W R d T (Succ W) k C _ B (normal_model G O M) TY)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite result_ren.
 match goal with |-derives ?L _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_lambda) in let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let ys:=constr:([k;C;lam ann body;B]) in let arg:=constr:(ArithmeticRelativeHornArguments.argument L rule R d T (Succ W) op
 [Var 0;Var 1;lam (Var 2) (Var 3);pi (Var 4) (Var 5)] ys) in
 pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as ec;
 pose proof (arg 2 eq_refl (here _ _)) as et;pose proof (arg 3 eq_refl (here _ _)) as eb end.
 cbn [nth] in et;unfold up in et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 match goal with |-derives ?L _=>
 assert (rp:forall j op args,j<length (ArithmeticRelativeHornSyntax.recursive ArithmeticNormalizedProgram.typing_lambda)->
 nth j (ArithmeticRelativeHornSyntax.recursive ArithmeticNormalizedProgram.typing_lambda) Zero=ArithmeticCheckerProgram.invoke op args->
 derives L (ArithmeticCheckerFacts.fact (up 11 T) (up 11 (Succ W)) op args)) by
 (intros j op args hj eq;exact (ArithmeticRelativeHornArguments.recursive_premise L ArithmeticNormalizedProgram.typing_lambda R d T (Succ W)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [k;C;lam ann body;B]) j op args hj eq (here _ _)));
 assert (ep:forall j args,j<2->
 nth j (ArithmeticRelativeHornSyntax.external ArithmeticNormalizedProgram.typing_lambda) Zero=ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Natural args->
 derives L (ArithmeticCheckerFacts.fact (up 11 R) (up 11 d) ArithmeticCheckerProgram.Natural args)) by
 (intros j args hj eq;exact (ArithmeticRelativeHornArguments.external_premise L ArithmeticNormalizedProgram.typing_lambda R d T (Succ W)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [k;C;lam ann body;B]) j ArithmeticCheckerProgram.Natural args hj eq (here _ _))) end.
 match goal with |-derives ?L _=>assert (EA:derives L (Eq (Var 4) (up 11 ann))) end.
 { apply symmetry;eapply (ArithmeticNormalReadIdentity.readback_identity _ true);
   [eapply (normal_model _ (up_parameters 11 O));apply under;exact pm|apply under;exact pn|].
   eapply ArithmeticFactTransport.transport;[|exact (rp 1 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl)].
   split;[exact en|split;[eapply ArithmeticBinaryConstructors.binary_first;exact et|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply (introduce _ (up_parameters 11 O) (up 11 k) (up 11 C) (up 11 ann) (up 11 body) (up 11 B) (Var 5) (Var 7) (Var 8) (Var 9) (Var 10)).
 - intros [|[|[|[|[|j]]]]] hj;cbn [nth];try lia;apply under;eapply (ArithmeticClauseAssignments.variable_bound 11 W G);lia.
 - apply and_intro.
   + eapply ArithmeticEquality.transitivity;[apply symmetry;exact eb|apply ArithmeticBinaryConstructors.binary_equal;[exact EA|apply eq_reflexivity]].
   + apply and_intro.
     * eapply ArithmeticFactTransport.transport;[|exact (rp 2 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Var 0;Var 1;Var 4;sort (Var 7)] ltac:(cbn;lia) eq_refl)].
       split;[exact en|split;[exact ec|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]].
     * apply and_intro;[exact (ep 0 [Var 7;Var 8] ltac:(lia) eq_refl)|apply and_intro].
       -- eapply ArithmeticFactTransport.transport;[|exact (rp 3 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 5;sort (Var 9)] ltac:(cbn;lia) eq_refl)].
          split;[apply successor;exact en|split;[apply ArithmeticBinaryConstructors.binary_equal;[exact ec|exact EA]|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
       -- apply and_intro;[exact (ep 1 [Var 9;Var 10] ltac:(lia) eq_refl)|apply and_intro].
          ++ eapply ArithmeticFactTransport.transport;[|exact (rp 5 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl)].
             split;[apply successor;exact en|split;[apply ArithmeticBinaryConstructors.binary_equal;[exact ec|exact EA]|split;[eapply ArithmeticBinaryConstructors.binary_second;exact et|split;[apply eq_reflexivity|exact tt]]]].
          ++ apply and_intro;[|apply under;exact pb].
             eapply ArithmeticFactTransport.transport;[|exact (rp 4 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ (Var 0);Var 5] ltac:(cbn;lia) eq_refl)].
             split;[apply successor;exact en|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticFusedLambdaComponents.
Print Assumptions ArithmeticFusedLambdaComponents.expose.
