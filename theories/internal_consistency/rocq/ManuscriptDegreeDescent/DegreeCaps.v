(** An upper bound for head and peak on the two pass wires. At an
    application the operator head is active. The operand's head and a
    lambda body's head may be latent, independently of the peak bound. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export BoundedWalk.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require PassRows Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticClauseAssignments ArithmeticSourceModelWitnesses ArithmeticLeastModelSubstitution
 ArithmeticHornModelSubstitution ArithmeticTermTowerBounds ArithmeticMaximumFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Inductive shape := sort_node | var_node | product_node | lambda_node | app_node.
Definition shapes := [sort_node;var_node;product_node;lambda_node;app_node].
Definition slot i:=match i with sort_node=>0|var_node=>1|product_node=>2|lambda_node=>3|app_node=>4 end.
Definition fields i (a:env) := let x:=a 0 in let k:=a 1 in match i with
 | sort_node=>[unary TSort (a 2);SubjectTags.zero_sort;x;k]
 | var_node=>[unary TVar (a 2);unary TVar (a 2);x;k]
 | product_node=>[binary TPi (a 2)(a 3);SubjectTags.zero_sort;x;k]
 | lambda_node=>[binary TLam (a 2)(a 3);binary TLam (SubjectTags.grades (a 4)(a 5))(a 6);x;k]
 | app_node=>[binary TApp (a 2)(a 3);binary TApp (a 4)(a 5);x;k]
 end.
Definition subtrees i (a:env):list query:=match i with
 | lambda_node=>[(Tree,[a 3;a 6;a 7;a 1])]
 | app_node=>[(Tree,[a 2;a 4;a 1;a 1]);(Tree,[a 3;a 5;a 6;a 1])]
 | _=>[] end.
Definition grades i (a:env):list query:=match i with
 | lambda_node=>[(Natural,[a 4;a 8]);(Natural,[a 5;a 9]);(Maximum,[Succ(a 8);a 9;a 10])]
 | _=>[] end.
Definition test i (a:env):=match i with lambda_node=>Le (a 10)(a 0)|_=>Eq Zero Zero end.
Definition rule i:=ArithmeticRelativeHornSyntax.Rule
 (make Tree (fields i Var) (map request (subtrees i Var)++map request(grades i Var))
 (match i with lambda_node=>[ArithmeticHornProofs.LessEq (Var 10)(Var 0)]|_=>[] end))
 (length(subtrees i Var)).
Definition program:=map rule shapes.
Definition table V W R D:=ArithmeticPositiveClosureSyntax.least
 (operator program (shift_term V)(shift_term R)(shift_term(Succ W))) D (Succ V).
Definition cap V D s h x k:=fact D (Succ V) Tree [s;h;x;k].
Lemma build G V W R:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ V))
 (table (shift_term V)(shift_term W)(shift_term R)(Var 0))).
Proof.
 pose proof(ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V)(shift_term R)(shift_term(Succ W)))
 (Succ V)(operator_bounded _ _ _ _)) as m. unfold ArithmeticPositiveActions.insert in m;
 rewrite ArithmeticRelativeHornActions.operator_rename in m;exact m.
Qed.
Lemma table_sub V W R D f:subst_formula f(table V W R D)=table (subst_term f V)(subst_term f W)(subst_term f R)(subst_term f D).
Proof. unfold table;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Definition arity i:=ArithmeticClauseFormula.local_count(body(rule i)).
Lemma install_locals G V W R D i a (M:derives G(table V W R D))(B:forall j,j<arity i->derives G(Le(a j)V))
 (C:CostProgram.facts G V D (subtrees i a))(O:CostProgram.facts G W R (grades i a))
 (T:derives G(test i a))(pay:derives G(Le(invoke Tree(fields i a))V)):
 derives G(fact D(Succ V)Tree(fields i a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program (rule i)(slot i) V R (Succ W) D (Succ V) a);
 [destruct i;reflexivity|exact M|exact B|destruct i;apply eq_reflexivity| | | |apply ArithmeticSuccessorDeductions.successor_monotone,pay].
 - destruct i;try apply eq_reflexivity;apply and_intro;[exact T|apply eq_reflexivity].
 - pose proof(CostProgram.values _ _ _ _ C)as P;destruct i;exact P.
 - pose proof(CostProgram.values _ _ _ _ O)as P;destruct i;exact P.
Qed.
Lemma install G V W R D i a (M:derives G(table V W R D))(B:forall j,derives G(Le(a j)V))
 (C:CostProgram.facts G V D (subtrees i a))(O:CostProgram.facts G W R (grades i a))
 (T:derives G(test i a))(pay:derives G(Le(invoke Tree(fields i a))V)):
 derives G(fact D(Succ V)Tree(fields i a)).
Proof. eapply install_locals;[exact M|intros;apply B|exact C|exact O|exact T|exact pay]. Qed.
Lemma inner i:recursive(rule i)=map request(subtrees i Var). Proof. destruct i;reflexivity. Qed.
Lemma outer i:external(rule i)=map request(grades i Var). Proof. destruct i;reflexivity. Qed.
Definition inspect_locals G V W R D s h x k Z (M:derives G(table V W R D))(P:derives G(cap V D s h x k))
 (use:forall i J f a,mv G J f->
 (forall j,j<arity i->derives J(Le(a j)(rename_term f V)))->
 (forall j,derives J(Eq(nth j(fields i a)Zero)(rename_term f(nth j[s;h;x;k]Zero))))->
 derives J(test i a)->PassRows.outcome_rows J (rename_term f D)(Succ(rename_term f V))(subtrees i a)->
 PassRows.outcome_rows J (rename_term f R)(Succ(rename_term f W))(grades i a)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|eapply ArithmeticRelativeHornCases.member_instance;
 [exact M|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)]].
 assert(one:forall i,ArithmeticRelativeHornCases.branch(rule i)G V R(Succ W)D(Succ V)(invoke Tree[s;h;x;k]) Z).
 { intro i;unfold ArithmeticRelativeHornCases.branch.
   set(r:=rule i);set(n:=ArithmeticClauseFormula.local_count(body r)).
   pose(E:=here(ArithmeticBoundedQuantifierBlocks.context n V G)
    (ArithmeticRelativeHornActions.matrix r R(Succ W)D(Succ V)(invoke Tree[s;h;x;k]))).
   apply(use i _ (fun j=>n+j) Var (ArithmeticSourceModelWitnesses.under_block n G V _)).
   - intros j lt;apply under,ArithmeticClauseAssignments.variable_bound,lt.
   - intro j;eapply(ArithmeticRelativeHornArguments.argument _ r _ _ _ _ Tree _ _ j eq_refl E).
   - pose proof(ArithmeticRelativeHornArguments.tests _ _ _ _ _ _ _ E)as T;destruct i;try apply eq_reflexivity;exact(and_left _ _ _ T).
   - intros j o ys eqj;eapply(ArithmeticRelativeHornArguments.recursive_premise _ r R (Succ W) D (Succ V) _ j o ys);
      [unfold r;rewrite inner;eapply PassRows.query_length,eqj|
       unfold r;rewrite inner;eapply PassRows.query_at,eqj|exact E].
   - intros j o ys eqj;eapply(ArithmeticRelativeHornArguments.external_premise _ r R (Succ W) D (Succ V) _ j o ys);
      [unfold r;rewrite outer;eapply PassRows.query_length,eqj|
       unfold r;rewrite outer;eapply PassRows.query_at,eqj|exact E]. }
 repeat split;first [apply one|exact tt].
Qed.
Definition inspect G V W R D s h x k Z (M:derives G(table V W R D))(P:derives G(cap V D s h x k))
 (use:forall i J f a,mv G J f->
 (forall j,derives J(Eq(nth j(fields i a)Zero)(rename_term f(nth j[s;h;x;k]Zero))))->
 derives J(test i a)->PassRows.outcome_rows J (rename_term f D)(Succ(rename_term f V))(subtrees i a)->
 PassRows.outcome_rows J (rename_term f R)(Succ(rename_term f W))(grades i a)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply inspect_locals;[exact M|exact P|intros i J f a m _;apply use,m]. Qed.
Print Assumptions build.
Print Assumptions install.
Print Assumptions inspect.
