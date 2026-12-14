(** The least finite table of variable-headed terms places no condition
    on application arguments. Its input and output rules are deductions
    of EA over the original raw constructors. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticPairDeductions ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticRelativeHornArguments
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornConstruction ArithmeticRelativeHornCases ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticSuccessorDeductions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedOccurrenceCopyHead ArithmeticTreeDeductions.
Module ArithmeticFusedOccurrenceCopyVariableSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Definition key t:=invoke Context[t].
Definition variable:=Rule {|head:=key(var(Var 0));premises:=[];guards:=[]|}0.
Definition application:=Rule {|head:=key(app(Var 0)(Var 1));premises:=[key(Var 0)];guards:=[]|}1.
Definition program:=[variable;application].
Definition model D Z:=least(operator program(shift_term(key D))(shift_term Zero)(shift_term Zero))Z(Succ(key D)).
Definition row D Z t:=ArithmeticCheckerFacts.fact Z(Succ(key D))Context[t].
Lemma key_ren t f:rn f(key t)=key(rn f t).
Proof. unfold key;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma key_sub t f:st f(key t)=key(st f t).
Proof. unfold key;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma model_ren D Z f:rename_formula f(model D Z)=model(rn f D)(rn f Z).
Proof. unfold model;rewrite least_rename,(operator_rename program(key D)Zero Zero f),key_ren;reflexivity. Qed.
Lemma model_sub D Z f:subst_formula f(model D Z)=model(st f D)(st f Z).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,(ArithmeticHornModelSubstitution.relative_operator_subst program(key D)Zero Zero f),key_sub;reflexivity. Qed.
Lemma row_ren D Z t f:rename_formula f(row D Z t)=row(rn f D)(rn f Z)(rn f t).
Proof. unfold row;rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term];rewrite key_ren;reflexivity. Qed.
Lemma row_sub D Z t f:subst_formula f(row D Z t)=row(st f D)(st f Z)(st f t).
Proof. unfold row;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term];rewrite key_sub;reflexivity. Qed.
Definition cap D:=ArithmeticFiniteSetActions.capacity(Succ(key D)).
Theorem fresh G D:derives G(BEx(cap D)(model(shift_term D)(Var 0))).
Proof. pose proof(ArithmeticFiniteLeastRelation.construct_least G(operator program(shift_term(key D))(shift_term Zero)(shift_term Zero))(Succ(key D))(operator_bounded _ _ _ _))as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite(operator_rename program(key D)Zero Zero S),key_ren in H;exact H. Qed.
Definition room G D t(H:derives G(Le t D)):derives G(Le(key t)(key D)).
Proof. unfold key,invoke;cbn [tuple_term];repeat first[exact H|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition variable_at G D Z x(M:derives G(model D Z))(B:derives G(Le(var x)D)):derives G(row D Z(var x)).
Proof. pose(a:=fun _:nat=>x);eapply(instance G program variable 0(key D)Zero Zero Z(Succ(key D))a(key(var x)));[reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone,room;exact B].
 intros;eapply transitive;[|exact(ArithmeticCallBounds.call_field G Context[D]0)];eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact B].
Defined.
Definition application_at G D Z f x(M:derives G(model D Z))(B:derives G(Le(app f x)D))(F:derives G(row D Z f)):derives G(row D Z(app f x)).
Proof. pose(a:=fun i=>nth i[f;x]Zero);eapply(instance G program application 1(key D)Zero Zero Z(Succ(key D))a(key(app f x)));[reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone,room;exact B].
 - intros [|[|i]] _;eapply transitive;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact B]|exact(ArithmeticCallBounds.call_field G Context[D]0)|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact B]|exact(ArithmeticCallBounds.call_field G Context[D]0)|destruct i;apply zero|apply reflexive].
 - change(derives G(And(inst(key f)(predicate Z(Succ(key D))))(Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact F|apply eq_reflexivity].
Defined.
Definition change G D Z t u(E:derives G(Eq t u))(H:derives G(row D Z t)):derives G(row D Z u).
Proof. eapply ArithmeticFactTransport.transport;[|exact H];split;[exact E|exact tt]. Defined.
Theorem open_row G D Z t X(M:derives G(model D Z))(H:derives G(row D Z t))
 (leaf:forall K f x,ext G K f->derives K(Eq(var x)(rn f t))->derives K(rename_formula f X))
 (node:forall K f a b,ext G K f->derives K(Eq(app a b)(rn f t))->derives K(row(rn f D)(rn f Z)a)->derives K(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticRelativeHornCases.run program G(key D)Zero Zero Z(Succ(key D))(key t));[|eapply ArithmeticRelativeHornCases.member_instance;[exact M|eapply and_left;exact H|eapply and_right;exact H]].
 split;[|split;[|exact tt]];unfold branch,raise.
 - match goal with |-derives (?F::?K) _=>pose(v:=here K F);eapply(leaf _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|exact(ArithmeticRelativeHornArguments.argument _ variable _ _ _ _ Context[var(Var 0)][t]0 eq_refl v)]end.
 - match goal with |-derives (?F::?K) _=>pose(v:=here K F);eapply(node _ (fun i=>2+i)(Var 0)(Var 1));[apply ArithmeticSourceModelWitnesses.under_block|exact(ArithmeticRelativeHornArguments.argument _ application _ _ _ _ Context[app(Var 0)(Var 1)][t]0 eq_refl v)|]end.
   pose(proof:=ArithmeticRelativeHornArguments.recursive_premise _ application Zero Zero Z(Succ(key D))(key t)0 Context[Var 0]ltac:(cbn;lia)eq_refl v).
   unfold row,up in *;cbn [rename_term] in proof;rewrite key_ren in proof;exact proof.
Qed.
End ArithmeticFusedOccurrenceCopyVariableSpine.
Print Assumptions ArithmeticFusedOccurrenceCopyVariableSpine.open_row.
