(** Recover every register, physical child, external premise and variable test
    for the depth-sensitive families of the actual six-rule checker. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingViews TypingRows.
From ManuscriptObservationCost Require Export BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticClauseAssignments ArithmeticRelativeHornArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Inductive family:=Erasure|Step|Signed.
Inductive tag:=SortNode|VarNode|PiNode|LamNode|AppNode|Equation (k:EquationProgram.instruction).
Definition groups f:=match f with
 |Erasure=>[SortNode;VarNode;PiNode;LamNode;AppNode]
 |Step=>map Equation [contract;left pi;right pi;left EquationProgram.lambda;right EquationProgram.lambda;left EquationProgram.app;right EquationProgram.app]
 |Signed=>map Equation [EquationProgram.refl;reduce;sym;trans] end.
Definition opcode_of f:=match f with Erasure=>Code|Step=>Context|Signed=>Tree end.
Definition rule i:=match i with SortNode=>TypingProgram.erase_sort|VarNode=>TypingProgram.erase_var|
 PiNode=>TypingProgram.erase_pi|LamNode=>TypingProgram.erase_lam|AppNode=>TypingProgram.erase_app|Equation _=>TypingProgram.erase_sort end.
Definition clause i:=match i with Equation k=>EquationProgram.clause k|_=>TypingProgram.clause(rule i)end.
Definition regs i:=match i with Equation k=>EquationRows.arity k|_=>TypingRows.arity(rule i)end.
Definition output i a:=match i with Equation k=>(operation k,EquationProgram.fields k a)|_=>TypingProgram.head_row(rule i)a end.
Definition kids i a:=match i with Equation k=>EquationProgram.child k a|_=>TypingProgram.recursive_rows(rule i)a end.
Definition ext i a:=match i with Equation k=>EquationProgram.syntax k a|_=>TypingProgram.original(rule i)a end.
Definition guard i a:=match i with VarNode=>Le(Succ(a 2))(a 0)|_=>Eq Zero Zero end.
Ltac nodes i:=destruct i;repeat match goal with h:EquationProgram.instruction|-_=>destruct h|h:EquationProgram.parent|-_=>destruct h end.
Lemma plan_at f:plan(opcode_of f)TypingProgram.program(map clause(groups f)).
Proof. destruct f;cbn[groups opcode_of clause rule map TypingProgram.program TypingProgram.instructions EquationProgram.program instructions List.app];
 repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma same_op f i (p:In i(groups f)):fst(output i Var)=opcode_of f.
Proof. destruct f;cbn [groups In map] in p;repeat destruct p as [<-|p];try contradiction;reflexivity. Qed.
Lemma arity i:ArithmeticClauseFormula.local_count(body(clause i))=regs i.
Proof. destruct i;first[apply TypingRows.width|apply EquationRows.width]. Qed.
Lemma physical i:ArithmeticHornProofs.head(body(clause i))=invoke(fst(output i Var))(snd(output i Var)).
Proof. nodes i;reflexivity. Qed.
Lemma inner i:recursive(clause i)=map request(kids i Var).
Proof. nodes i;reflexivity. Qed.
Lemma outer i:external(clause i)=map request(ext i Var).
Proof. nodes i;reflexivity. Qed.
Theorem inspect G V R m H f xs Z (M:derives G(TypingProgram.model V R m H))
 (row:derives G(fact H(Succ V)(opcode_of f)xs))
 (use:forall i,In i(groups f)->forall J g,mv G J g->
 (forall j,j<regs i->derives J(Le(Var j)(rename_term g V)))->
 (forall j,derives J(Eq(nth j(snd(output i Var))Zero)(rename_term g(nth j xs Zero))))->
 TypingViews.premises J(rename_term g H)(Succ(rename_term g V))(kids i Var)->
 TypingViews.premises J(rename_term g R)(rename_term g m)(ext i Var)->
 derives J(guard i Var)->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply run;[|eapply(prune _ _ _ (plan_at f));eapply member_instance;[exact M|exact(and_left _ _ _ row)|exact(and_right _ _ _ row)]].
 assert(each:forall i,In i(groups f)->branch(clause i) G V R m H (Succ V)(invoke(opcode_of f)xs)Z).
 { intros i h;unfold branch;set(r:=clause i);set(b:=ArithmeticClauseFormula.local_count(body r)).
   pose(D:=here (ArithmeticBoundedQuantifierBlocks.context b V G)
    (ArithmeticRelativeHornActions.matrix r R m H (Succ V)(invoke(opcode_of f)xs))).
   apply(use i h _ (fun j=>b+j)).
   - intros F P;apply under,ArithmeticBoundedQuantifierBlocks.push,P.
   - intros j lt;apply under,ArithmeticClauseAssignments.variable_bound;unfold b,r;rewrite arity;exact lt.
   - intro j;eapply(argument _ r R m H (Succ V)(opcode_of f) _ xs j);[unfold r;rewrite physical,(same_op _ _ h);reflexivity|exact D].
   - intros j op fs E;eapply(recursive_premise _ r R m H (Succ V) _ j op fs);
     [unfold r;rewrite inner;eapply TypingViews.query_length,E|unfold r;rewrite inner;eapply TypingViews.query_at,E|exact D].
   - intros j op fs E;eapply(external_premise _ r R m H (Succ V) _ j op fs);
     [unfold r;rewrite outer;eapply TypingViews.query_length,E|unfold r;rewrite outer;eapply TypingViews.query_at,E|exact D].
   - destruct i;first[apply eq_reflexivity|exact(and_left _ _ _(ArithmeticRelativeHornArguments.tests _ r R m H (Succ V) _ D))]. }
 assert(all_nodes:forall ls,(forall i,In i ls->branch(clause i) G V R m H (Succ V)(invoke(opcode_of f)xs)Z)->
   branches(map clause ls)G V R m H(Succ V)(invoke(opcode_of f)xs)Z).
 { induction ls as [|x xs0 ih];intro all0;[exact tt|split;[apply all0;left;reflexivity|apply ih;intros j h;apply all0;right;exact h]]. }
 exact(all_nodes _ each).
Qed.
Print Assumptions inspect.
