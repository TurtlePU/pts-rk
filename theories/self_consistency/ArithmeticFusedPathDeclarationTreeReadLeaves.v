(** Eliminate the original finite grammar and the literal three
    substitution clauses on a variable. A variable operand keeps every
    variable leaf a variable after the observed read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRows ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonSyntax
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSubstitutionVariableCases
 ArithmeticClauseArguments ArithmeticSourceModelWitnesses ArithmeticHornCases ArithmeticHornPruning ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticHornProofs
 ArithmeticConstructorInversion ArithmeticRigidReadback ArithmeticTypedSourcePackets ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedSymbolicReachedSort
 ArithmeticFactTransport ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCapturedBinderRead.
Module ArithmeticFusedPathDeclarationTreeReadLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module A:=ArithmeticBinderSkeletonGrammar.ArithmeticBinderSkeletonGrammar. Module V:=ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation var:=(unary TVar). Local Abbreviation tag:=A.leaf_tag.
Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition capacity G W:derives G(Le W(A.width W)).
Proof. apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound. Qed.
Definition cases G W X t Z (m:derives G(A.model W X))(size:derives G(Le t W))(member:derives G(mem X t))
 (leaf:forall J f flag a,mv G J f->derives J(Eq(rn f t)(unary(tag flag)a))->derives J(rename_formula f Z))
 (node:forall J f flag a b,mv G J f->derives J(Eq(rn f t)(binder flag a b))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticHornCases.run A.rules G(A.width W)X(Succ(A.width W))t Z);[|eapply ArithmeticHornPruning.member_instance;[exact m|apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _ size(capacity _ _))|exact member]].
 unfold ArithmeticHornCases.branches;repeat split;try exact tt;unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
 - eapply(leaf _ (fun i=>1+i) false(Var 0)(ArithmeticSourceModelWitnesses.under_block 1 G(A.width W)_));apply symmetry;eapply and_left;apply here.
 - eapply(leaf _ (fun i=>1+i) true(Var 0)(ArithmeticSourceModelWitnesses.under_block 1 G(A.width W)_));apply symmetry;eapply and_left;apply here.
 - eapply(node _ (fun i=>2+i) false(Var 0)(Var 1)(ArithmeticSourceModelWitnesses.under_block 2 G(A.width W)_));apply symmetry;eapply and_left;apply here.
 - eapply(node _ (fun i=>2+i) true(Var 0)(Var 1)(ArithmeticSourceModelWitnesses.under_block 2 G(A.width W)_));apply symmetry;eapply and_left;apply here.
Qed.
Definition terminal G Q X n raw h z flag a (grammar:derives G(A.model(normal_bound Q)X))(read:derives G(rd Q n raw h z))
 (out:derives G(Eq(unary(tag flag)a)z)):derives G(mem X z).
Proof.
 pose(zb:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 read).
 eapply ArithmeticBinderSkeletonSyntax.member_eq;[exact out|eapply A.leaf_member;[exact grammar|eapply left_equality;[apply symmetry;exact out|exact(transitive _ _ _ _ zb(capacity _ _))]]].
Qed.
Definition raw_leaf G Q X n raw h z a (mq:derives G(conditions Q))(grammar:derives G(A.model(normal_bound Q)X))(read:derives G(rd Q n raw h z))
 (value:derives G(Eq(var a)raw)):derives G(mem X z).
Proof.
 eapply(terminal G Q X n raw h z true a grammar read). eapply(ArithmeticRigidReadback.leaf G true);[exact(normal_model _ _ mq)|eapply ArithmeticFactTransport.transport;[|exact read];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact value]].
Qed.
Definition branch kind G Q X n k name a raw h z (mq:derives G(conditions Q))(grammar:derives G(A.model(normal_bound Q)X))(read:derives G(rd Q n raw h z)):
 ArithmeticHornCases.branch(V.clause kind)G(syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(invoke Substitute[k;var name;var a;raw])(mem X z).
Proof.
 unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(len:=ArithmeticClauseFormula.local_count(V.clause kind)). pose(f:=fun i=>len+i). pose(P:=rename_parameters f Q).
 match goal with |-derives (?F::?C) _=>pose(J:=F::C);pose(push:=ArithmeticSourceModelWitnesses.under_block len G(syntax_bound Q)F);pose(row0:=here C F)end.
 pose proof(V.output_equation J kind(syntax_table Q)(Succ(syntax_bound Q))k(var name)a raw row0)as output.
 pose proof(ArithmeticClauseArguments.argument J(V.clause kind)(syntax_table Q)(Succ(syntax_bound Q))Substitute[Var 0;Var 1;var(Var 2);V.output kind][k;var name;var a;raw]1(V.head_exact kind)row0)as operand;
 cbn [nth]in operand;unfold up in operand;rewrite ArithmeticArgumentPruning.unary_rename in operand.
 rewrite ArithmeticFiniteSetActions.member_rename.
 pose(main:=raw_leaf J P(rn f X)(rn f n)(rn f raw)(rn f h)(rn f z)).
 assert(mr:derives J(conditions P))by(take push mq conditions_rename). assert(gr:derives J(A.model(normal_bound P)(rn f X)))by(take push grammar A.model_rename).
 assert(rr:derives J(rd P(rn f n)(rn f raw)(rn f h)(rn f z)))by(take push read ArithmeticTypedSourcePackets.read_rename).
 destruct kind;[exact(main(Var 2)mr gr rr output)|eapply(main(rn f name)mr gr rr);eapply transitivity;[apply symmetry;exact operand|exact output]|exact(main(Var 3)mr gr rr output)].
Qed.
Definition leaf G Q X n k name t raw h z flag a (mq:derives G(conditions Q))(model:derives G(A.model(normal_bound Q)X))
 (op:derives G(row Q n k(var name)t raw h z))(shape:derives G(Eq t(unary(tag flag)a))):derives G(mem X z).
Proof.
 destruct flag.
 - assert(src:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;var name;var a;raw]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ op)];eqs).
   eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar _ _ _ k(var name)a raw(original_model _ _ mq)src)].
   split;[eapply(branch V.Below);[exact mq|exact model|exact(and_right _ _ _ op)]|split;[eapply(branch V.Selected);[exact mq|exact model|exact(and_right _ _ _ op)]|split;[eapply(branch V.Above);[exact mq|exact model|exact(and_right _ _ _ op)]|exact tt]]].
 - eapply(terminal G Q X n raw h z false a model(and_right _ _ _ op));exact(ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mq op shape).
Qed.
End ArithmeticFusedPathDeclarationTreeReadLeaves.
Print Assumptions ArithmeticFusedPathDeclarationTreeReadLeaves.leaf.
