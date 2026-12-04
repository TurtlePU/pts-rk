(** Inspect only the clauses of the actual relative Walk graph. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkProgram.
From ManuscriptObservationCost Require Export RowInduction.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Definition tree i:=match i with WalkProgram.nil_args|WalkProgram.cons_args=>false|_=>true end.
Definition opcode_of (b:bool):=if b then Tree else Children.
Definition group (b:bool):=if b then [WalkProgram.sort;below;WalkProgram.selected;above;WalkProgram.abstraction;WalkProgram.application]
 else [WalkProgram.nil_args;WalkProgram.cons_args].
Definition globals (z:env):=WalkProgram.model (z 0)(z 2)(z 3)(z 1).
Lemma pruned b:plan (opcode_of b) WalkProgram.program (map WalkProgram.clause (group b)).
Proof. destruct b;cbn [group program WalkProgram.rules map opcode_of];
 repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma group_tag t k (H:In k(group t)):tree k=t.
Proof. destruct t;cbn [group In] in H;repeat destruct H as [<-|H];try contradiction;reflexivity. Qed.
Lemma head_eq i:ArithmeticHornProofs.head(body(WalkProgram.clause i))=invoke (opcode_of(tree i)) (snd(WalkProgram.output i Var)).
Proof. destruct i;reflexivity. Qed.
Lemma inspector G z t fs Z (M:derives G(globals z))(D:derives G(fact(z 1)(Succ(z 0))(opcode_of t)fs))
 (use:forall i,In i(group t)->forall J f,mv G J f->
 (forall j,derives J(Eq(nth j(snd(WalkProgram.output i Var))Zero)(rn f(nth j fs Zero))))->
 facts J(rn f(z 0))(rn f(z 1))(WalkProgram.children i Var)->
 facts J(rn f(z 3))(rn f(z 2))(WalkProgram.original i Var)->derives J(WalkProgram.condition i Var)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply run;[|eapply(prune _ _ _ (pruned t));eapply member_instance;[exact M|exact(and_left _ _ _ D)|exact(and_right _ _ _ D)]].
 assert(each:forall i,In i(group t)->branch(WalkProgram.clause i) G (z 0)(z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs)Z).
 { intros i inc;unfold branch;set(r:=WalkProgram.clause i);set(n:=ArithmeticClauseFormula.local_count(body r)).
   pose(p:=here (ArithmeticBoundedQuantifierBlocks.context n (z 0) G)(matrix r (z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs))).
   apply(use i inc _ (fun x=>n+x)).
   - intros A Q;apply under,ArithmeticBoundedQuantifierBlocks.push,Q.
   - intros j;eapply(argument _ r _ _ _ _ (opcode_of t) _ fs j);[rewrite <-(group_tag _ _ inc);apply head_eq|exact p].
   - destruct i;cbn [WalkProgram.children facts];repeat match goal with |- prod _ _=>split end;try solve [first [exact tt|
     eapply(recursive_premise _ r (z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs) 0);[cbn;lia|reflexivity|exact p]|
     eapply(recursive_premise _ r (z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs) 1);[cbn;lia|reflexivity|exact p]]].
   - destruct i;cbn [WalkProgram.original facts];repeat match goal with |- prod _ _=>split end;try solve [first [exact tt|
     eapply(external_premise _ r (z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs) 0);[cbn;lia|reflexivity|exact p]]].
   - destruct i;first [apply eq_reflexivity|exact(and_left _ _ _ (ArithmeticRelativeHornArguments.tests _ r _ _ _ _ _ p))]. }
 assert (collect:forall ks,(forall i,In i ks->branch(WalkProgram.clause i) G (z 0)(z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs)Z)->
 branches(map WalkProgram.clause ks) G (z 0)(z 2)(Succ(z 3))(z 1)(Succ(z 0))(invoke(opcode_of t)fs)Z).
 { induction ks as [|k ks IH];intro take;[exact tt|split;[apply take;left;reflexivity|apply IH;intros j L;apply take;right;exact L]]. }
 exact(collect _ each).
Qed.
