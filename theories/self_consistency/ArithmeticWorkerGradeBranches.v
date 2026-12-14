(** Adding a fixed amount to the rank respects all twenty-one original Horn clauses, including the strictly lower beta call. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticRememberedInvariant ArithmeticFiniteSets.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticWorkerGradeInputs ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticHornProofs ArithmeticHereditaryConstructors ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticWorkerGradeBranches.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticWorkerGradeSyntax.ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import StructuralCodes ArithmeticWorkerGradeInputs.ArithmeticWorkerGradeInputs ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition destination G P N d Q x c:=branch c G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x
 (at_code (worker_bound P) (worker_bound N) (worker_table N) d x).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition beta G N d r n a t u v (K:derives G (conditions N))
 (H:derives G (fact (worker_table N) (Succ (worker_bound N)) (slot SubstituteForm) [Add d r;Zero;n;t;u;v]))
 (B:derives G (Le (query Apply [Add d (Succ r);n;binary TLam a t;u;v]) (worker_bound N))):
 derives G (fact (worker_table N) (Succ (worker_bound N)) (slot Apply) [Add d (Succ r);n;binary TLam a t;u;v]).
Proof.
 assert (E:derives G (Eq (query Apply [Add d (Succ r);n;binary TLam a t;u;v]) (query Apply [Succ (Add d r);n;binary TLam a t;u;v]))).
 { apply ArithmeticFactTransport.call_equal;split;[apply arithmetic,addition_successor|repeat (split;[apply eq_reflexivity|]);exact tt]. }
 eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact E|eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ N K)|exact H|eapply left_equality;[exact E|exact B]]].
Defined.
Local Ltac start G P N d Q x S C B len cl op r xs DS DC Bound:=
 let A:=fresh in pose proof (push len (worker_bound P) G _ S) as A;unfold raise in A;rewrite setup_rename in A;
 let R:=fresh in pose proof (push len (worker_bound P) G _ C) as R;unfold raise in R;rewrite candidate_rename in R;
 let F:=fresh in pose proof (push len (worker_bound P) G _ B) as F;unfold raise in F;cbn [rename_formula] in F;
 unfold destination,branch,raise;rewrite at_rename;
 match goal with |-derives (?M::?J) _=>
 let E:=fresh in assert (E:derives (M::J) (Eq (query op (r::xs)) (up len x))) by (eapply and_left;apply here);
 pose proof (under J M _ A) as DS;pose proof (under J M _ R) as DC;
 assert (Bound:derives (M::J) (Le (query op (Add (up len d) r::xs)) (worker_bound (up_parameters len N))))
 by (eapply (headroom _ (up_parameters len P) (up_parameters len N));[exact DS|eapply left_equality;[apply symmetry;exact E|apply under;exact F]]);
 eapply at_equal;[exact E|];apply (ArithmeticWorkerGradeSyntax.introduce _ _ _ _ _ (ArithmeticWorkerGradeSyntax.code op) r (tuple_term xs));
 change (derives (M::J) (fact (worker_table (up_parameters len N)) (Succ (worker_bound (up_parameters len N))) (slot op) (Add (up len d) r::xs))) end.
Local Ltac rec_at cl j op args:=match goal with |-derives (?F::?J) _=>exact (recursive_premise _ cl _ _ _ _ _ j (slot op) args ltac:(cbn;lia) eq_refl (here J F)) end.
Local Ltac ext_at cl j op args:=match goal with |-derives (?F::?J) _=>exact (external_premise _ cl _ _ _ _ _ j op args ltac:(cbn;lia) eq_refl (here J F)) end.
Section Branches.
Variables (G:list formula) (P N:parameters) (d Q x:term).
Hypotheses (S:derives G (setup P N d)) (C:derives G (candidate (worker_bound P) (worker_table P) (worker_bound N) (worker_table N) d Q))
 (B:derives G (Le x (worker_bound P))).
Definition sort : destination G P N d Q x replace_sort.
Proof.
 start G P N d Q x S C B 4 replace_sort Replace (Var 0) [Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.replace_sort;[eapply worker_model;get DS|eapply (external _ (up_parameters 4 P) (up_parameters 4 N));[exact DS|ext_at replace_sort 0 Scope [Var 1;unary TSort (Var 3)]]|exact Bound].
Defined.
Definition variable : destination G P N d Q x replace_variable.
Proof.
 start G P N d Q x S C B 6 replace_variable Replace (Var 0) [Var 1;Var 2;unary TVar (Var 3);Var 5] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.replace_variable;[eapply worker_model;get DS|eapply (old _ (up_parameters 6 P) (up_parameters 6 N));[exact DS|exact DC|rec_at replace_variable 0 EnvGet [Var 2;Var 4;Var 5]]|
 eapply (external _ (up_parameters 6 P) (up_parameters 6 N));[exact DS|ext_at replace_variable 0 Natural [Var 3;Var 4]]|exact Bound].
Defined.
Definition product : destination G P N d Q x (replace_binder TPi).
Proof.
 start G P N d Q x S C B 8 (replace_binder TPi) Replace (Var 0) [Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.replace_product;[eapply worker_model;get DS|eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Replace);[reflexivity|exact DC|rec_at (replace_binder TPi) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5]]|
 eapply (old _ (up_parameters 8 P) (up_parameters 8 N));[exact DS|exact DC|rec_at (replace_binder TPi) 1 EnvShift [Var 2;Var 7]]|
 eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Replace);[reflexivity|exact DC|rec_at (replace_binder TPi) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]]|exact Bound].
Defined.
Definition lambda : destination G P N d Q x (replace_binder TLam).
Proof.
 start G P N d Q x S C B 8 (replace_binder TLam) Replace (Var 0) [Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.replace_lambda;[eapply worker_model;get DS|eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Replace);[reflexivity|exact DC|rec_at (replace_binder TLam) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5]]|
 eapply (old _ (up_parameters 8 P) (up_parameters 8 N));[exact DS|exact DC|rec_at (replace_binder TLam) 1 EnvShift [Var 2;Var 7]]|
 eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Replace);[reflexivity|exact DC|rec_at (replace_binder TLam) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]]|exact Bound].
Defined.
Definition application : destination G P N d Q x replace_application.
Proof.
 start G P N d Q x S C B 8 replace_application Replace (Var 0) [Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.replace_application;[eapply worker_model;get DS|eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Replace);[reflexivity|exact DC|rec_at replace_application 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5]]|
 eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Replace);[reflexivity|exact DC|rec_at replace_application 1 Replace [Var 0;Var 1;Var 2;Var 4;Var 6]]|
 eapply (raised _ (up_parameters 8 P) (up_parameters 8 N) _ _ Apply);[reflexivity|exact DC|rec_at replace_application 2 Apply [Var 0;Var 1;Var 5;Var 6;Var 7]]|exact Bound].
Defined.
Definition apply_sort : destination G P N d Q x (apply_leaf TSort).
Proof.
 start G P N d Q x S C B 4 (apply_leaf TSort) Apply (Var 0) [Var 1;unary TSort (Var 2);Var 3;binary TApp (unary TSort (Var 2)) (Var 3)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.apply_sort;[eapply worker_model;get DS|exact Bound].
Defined.
Definition apply_variable : destination G P N d Q x (apply_leaf TVar).
Proof.
 start G P N d Q x S C B 4 (apply_leaf TVar) Apply (Var 0) [Var 1;unary TVar (Var 2);Var 3;binary TApp (unary TVar (Var 2)) (Var 3)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.apply_variable;[eapply worker_model;get DS|exact Bound].
Defined.
Definition apply_product : destination G P N d Q x (apply_node TPi).
Proof.
 start G P N d Q x S C B 5 (apply_node TPi) Apply (Var 0) [Var 1;binary TPi (Var 2) (Var 3);Var 4;binary TApp (binary TPi (Var 2) (Var 3)) (Var 4)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.apply_product;[eapply worker_model;get DS|exact Bound].
Defined.
Definition apply_application : destination G P N d Q x (apply_node TApp).
Proof.
 start G P N d Q x S C B 5 (apply_node TApp) Apply (Var 0) [Var 1;binary TApp (Var 2) (Var 3);Var 4;binary TApp (binary TApp (Var 2) (Var 3)) (Var 4)] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.apply_application;[eapply worker_model;get DS|exact Bound].
Defined.
Definition contract : destination G P N d Q x apply_beta.
Proof.
 start G P N d Q x S C B 6 apply_beta Apply (Succ (Var 0)) [Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] DS DC Bound.
 eapply beta;[get DS|eapply (raised _ (up_parameters 6 P) (up_parameters 6 N) _ _ SubstituteForm);[reflexivity|exact DC|rec_at apply_beta 0 SubstituteForm [Var 0;Zero;Var 1;Var 3;Var 4;Var 5]]|exact Bound].
Defined.
Definition substitution : destination G P N d Q x substitute_form.
Proof.
 start G P N d Q x S C B 7 substitute_form SubstituteForm (Var 0) [Var 1;Var 2;Var 3;Var 4;Var 5] DS DC Bound.
 eapply ArithmeticHereditaryConstructors.substitute;[eapply worker_model;get DS|eapply (old _ (up_parameters 7 P) (up_parameters 7 N));[exact DS|exact DC|rec_at substitute_form 0 Push [Var 1;Var 2;Var 4;Var 6]]|
 eapply (raised _ (up_parameters 7 P) (up_parameters 7 N) _ _ Replace);[reflexivity|exact DC|rec_at substitute_form 1 Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5]]|exact Bound].
Defined.
Definition unranked cl op xs (E:ArithmeticHornProofs.head (ArithmeticRelativeHornSyntax.body cl)=query op xs) (F:ranked op=false):destination G P N d Q x cl.
Proof. unfold destination,branch,raise;rewrite at_rename;eapply (at_equal _ _ _ _ _ (query op xs));[rewrite <-E;eapply and_left;apply here|apply idle,F]. Defined.
Definition all : branches program G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x
 (at_code (worker_bound P) (worker_bound N) (worker_table N) d x).
Proof.
 split;[eapply (unranked _ EnvGet);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ EnvGet);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ EnvShift);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ EnvShift);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ Identity);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ Identity);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ Push);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ Push);[reflexivity|reflexivity]|].
 split;[exact sort|].
 split;[exact variable|].
 split;[exact product|].
 split;[exact lambda|].
 split;[exact application|].
 split;[exact apply_sort|].
 split;[exact apply_variable|].
 split;[exact apply_product|].
 split;[exact apply_application|].
 split;[exact contract|].
 split;[exact substitution|].
 split;[eapply (unranked _ EnvScope);[reflexivity|reflexivity]|].
 split;[eapply (unranked _ EnvScope);[reflexivity|reflexivity]|exact tt].
Defined.
End Branches.
End ArithmeticWorkerGradeBranches.
Print Assumptions ArithmeticWorkerGradeBranches.all.
