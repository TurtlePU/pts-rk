(** Source-only local premises and explicitly constructible application
    models. All capacities depend only on the four original model carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticRawInterchangeSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticTypedModelSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryNaturalityBudget.
Module ArithmeticElementaryApplicationSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Definition normal_data Q (f:nat->term):=And (conditions Q)
 (And (ArithmeticHereditaryNormalSyntax.normal Q (Succ (f 1)) (f 4))
 (And (ArithmeticHereditaryNormalSyntax.normal Q (f 1) (f 5))
 (And (ArithmeticHereditaryNormalSyntax.environment Q (f 0) (f 2))
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [f 0;f 1;f 2])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [Succ (f 0);Succ (f 1);ArithmeticRawInterchangeSyntax.lifted (f 3)])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvShift [f 2;f 3])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [f 1;f 5])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [Succ (f 1);f 4])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;f 5;f 4;f 6])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.ReadN [f 1;f 6;f 11;f 7])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 12;Succ (f 0);ArithmeticRawInterchangeSyntax.lifted (f 3);f 4;f 8])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 13;f 0;f 2;f 5;f 9])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 14;f 0;f 2;f 7;f 10])
 (Eq Zero Zero)))))))))))))).
Lemma normal_data_rename Q f rho : rename_formula rho (normal_data Q f)=normal_data (rename_parameters rho Q) (fun z=>rename_term rho (f z)).
Proof. unfold normal_data;cbn [rename_formula];rewrite conditions_rename,
 !ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticHereditaryNormalSyntax.environment_rename,
 !ArithmeticHereditaryFacts.fact_rename,!fact_rename,ArithmeticNormalizedFacts.fact_rename;
 cbn [map rename_term];rewrite !ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition normal_0 G Q f (HI:derives G (normal_data Q f)) : derives G (conditions Q).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_1 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ (f 1)) (f 4)).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_2 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryNormalSyntax.normal Q (f 1) (f 5)).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_3 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryNormalSyntax.environment Q (f 0) (f 2)).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_4 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [f 0;f 1;f 2]).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_5 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [Succ (f 0);Succ (f 1);ArithmeticRawInterchangeSyntax.lifted (f 3)]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_6 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvShift [f 2;f 3]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_7 G Q f (HI:derives G (normal_data Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [f 1;f 5]).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_8 G Q f (HI:derives G (normal_data Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [Succ (f 1);f 4]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_9 G Q f (HI:derives G (normal_data Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;f 5;f 4;f 6]).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_10 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.ReadN [f 1;f 6;f 11;f 7]).
Proof. do 10 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_11 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 12;Succ (f 0);ArithmeticRawInterchangeSyntax.lifted (f 3);f 4;f 8]).
Proof. do 11 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_12 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 13;f 0;f 2;f 5;f 9]).
Proof. do 12 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_13 G Q f (HI:derives G (normal_data Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 14;f 0;f 2;f 7;f 10]).
Proof. do 13 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_data Q (f:nat->term):=And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 9;f 21])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 21;unary TSort (f 22)])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [Succ (f 0);binary GExtend (f 19) (f 21);f 8;unary TSort (f 24)])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 10;unary TSort (f 24)])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Normal [f 0;f 10])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.ReadN [f 0;f 9;f 26;f 9])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [f 22;f 23])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [f 24;f 25])
 (Eq Zero Zero))))))))).
Lemma typing_data_rename Q f rho : rename_formula rho (typing_data Q f)=typing_data (rename_parameters rho Q) (fun z=>rename_term rho (f z)).
Proof. unfold typing_data;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename,!fact_rename;
 cbn [map rename_term];rewrite !binary_rename,!unary_rename;reflexivity. Qed.
Definition typing_0 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)]).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_1 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 9;f 21]).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_2 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 21;unary TSort (f 22)]).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_3 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [Succ (f 0);binary GExtend (f 19) (f 21);f 8;unary TSort (f 24)]).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_4 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 10;unary TSort (f 24)]).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_5 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.Normal [f 0;f 10]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_6 G Q f (HI:derives G (typing_data Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.ReadN [f 0;f 9;f 26;f 9]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_7 G Q f (HI:derives G (typing_data Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [f 22;f 23]).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition typing_8 G Q f (HI:derives G (typing_data Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [f 24;f 25]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition inputs Q f:=And (normal_data Q f) (typing_data Q f).
Lemma inputs_rename Q f rho : rename_formula rho (inputs Q f)=inputs (rename_parameters rho Q) (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula];rewrite normal_data_rename,typing_data_rename;reflexivity. Qed.
Definition head V:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [V;V;binary TApp V V;V].
Lemma head_rename V rho : rename_term rho (head V)=head (rename_term rho V).
Proof. unfold head,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite binary_rename;reflexivity. Qed.
Lemma head_subst V sigma : subst_term sigma (head V)=head (subst_term sigma V).
Proof. unfold head,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];reflexivity. Qed.
Definition capacity Q:=ArithmeticElementaryNaturalityBudget.capacity (syntax_bound Q) (normal_bound Q) (worker_bound Q) (entry_bound Q).
Lemma capacity_rename Q rho : rename_term rho (capacity Q)=capacity (rename_parameters rho Q).
Proof. change (rename_term rho (ArithmeticElementaryNormalTypeNaturality.capacity Q (fun _=>Zero))=
 ArithmeticElementaryNormalTypeNaturality.capacity (rename_parameters rho Q) (fun _=>Zero)).
 rewrite ArithmeticElementaryNormalTypeNaturality.capacity_rename;reflexivity. Qed.
Lemma capacity_subst Q sigma : subst_term sigma (capacity Q)=capacity (subst_parameters sigma Q).
Proof. unfold capacity;rewrite ArithmeticElementaryNaturalityBudget.public_capacity_subst;reflexivity. Qed.
Definition seed Q:=Add (syntax_bound Q) (Add (normal_bound Q) (Add (worker_bound Q)
 (Add (entry_bound Q) (Add (capacity Q) (head (normal_bound Q)))))).
Lemma seed_rename Q rho : rename_term rho (seed Q)=seed (rename_parameters rho Q).
Proof. unfold seed;cbn [rename_term];rewrite capacity_rename,head_rename;reflexivity. Qed.
Lemma seed_subst Q sigma : subst_term sigma (seed Q)=seed (subst_parameters sigma Q).
Proof. unfold seed;cbn [subst_term];rewrite capacity_subst,head_subst;reflexivity. Qed.
Definition target Q R N T J:=ArithmeticTypedModelSyntax.instance (seed Q) R N T J.
Definition instance Q (f:nat->term) R N z:=match z with
 |15=>ArithmeticTypedModelSyntax.syntax_limit (seed Q)|16=>R
 |17=>ArithmeticTypedModelSyntax.normal_limit (seed Q)|18=>N|_=>f z end.
Lemma instance_rename Q f R N rho z : rename_term rho (instance Q f R N z)=
 instance (rename_parameters rho Q) (fun i=>rename_term rho (f i)) (rename_term rho R) (rename_term rho N) z.
Proof. unfold instance;do 19 (destruct z as [|z];[cbn beta iota;
 rewrite ?ArithmeticTypedModelSyntax.syntax_limit_rename,?ArithmeticTypedModelSyntax.normal_limit_rename,?seed_rename;reflexivity|]);reflexivity. Qed.
Definition point Q (f:nat->term) R N T J:=And (ArithmeticTypedModelSyntax.point (seed Q) R N T J)
 (ArithmeticNormalizedFacts.fact N (Succ (ArithmeticTypedModelSyntax.normal_limit (seed Q))) ArithmeticNormalizedProgram.Typing
 [f 0;f 19;binary TApp (f 20) (f 9);f 10]).
Definition package Q f:=ArithmeticBoundedQuantifierBlocks.exists_block 4 (ArithmeticTypedModelSyntax.storage (seed Q))
 (point (up_parameters 4 Q) (fun z=>up 4 (f z)) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename Q f R N T J rho : rename_formula rho (point Q f R N T J)=point (rename_parameters rho Q)
 (fun z=>rename_term rho (f z)) (rename_term rho R) (rename_term rho N) (rename_term rho T) (rename_term rho J).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedModelSyntax.point_rename,ArithmeticNormalizedFacts.fact_rename;
 cbn [map rename_term];rewrite ArithmeticTypedModelSyntax.normal_limit_rename,!seed_rename,binary_rename;reflexivity. Qed.
Lemma package_rename Q f rho : rename_formula rho (package Q f)=package (rename_parameters rho Q) (fun z=>rename_term rho (f z)).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,
 ArithmeticTypedModelSyntax.storage_rename,seed_rename,up_parameters_rename;
 unfold point;cbn beta;rewrite !up_rename;reflexivity. Qed.
End ArithmeticElementaryApplicationSyntax.
