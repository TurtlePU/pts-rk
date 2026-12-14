(** The four possible producers of Tree in the joint table. A signed child in
    the symmetry or transitivity case has a strictly smaller physical code. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticHornProofs ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticPrefixRules.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticHornProofs.ArithmeticHornProofs.
Definition signed := [refl;reduce;sym;trans].
Lemma group : plan Tree TypingProgram.program (map EquationProgram.clause signed).
Proof. cbn [TypingProgram.program TypingProgram.instructions EquationProgram.program instructions signed map List.app].
 repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma same k (K:In k signed):operation k=Tree.
Proof. cbn in K;destruct K as [<-|[<-|[<-|[<-|[]]]]];reflexivity. Qed.
Lemma inner k:recursive(EquationProgram.clause k)=map request(child k Var).
Proof. destruct k;repeat match goal with p:parent|-_=>destruct p end;reflexivity. Qed.
Lemma outer k:external(EquationProgram.clause k)=map request(syntax k Var).
Proof. destruct k;repeat match goal with p:parent|-_=>destruct p end;reflexivity. Qed.
Theorem cases G V R m H xs Z (M:derives G(TypingProgram.model V R m H))(P:derives G(fact H(Succ V)Tree xs))
 (use:forall k,In k signed->forall J f a,TypingViews.moves G J f->
 (forall j,derives J(Eq(nth j(fields k a)Zero)(rename_term f(nth j xs Zero))))->
 TypingViews.premises J(rename_term f H)(Succ(rename_term f V))(child k a)->
 TypingViews.premises J(rename_term f R)(rename_term f m)(syntax k a)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply run;[|eapply(prune _ _ _ group);eapply member_instance;[exact M|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)]].
 assert(each:forall k,In k signed->branch (EquationProgram.clause k) G V R m H (Succ V)(invoke Tree xs) Z).
 { intros k I;unfold branch.
   set(r:=EquationProgram.clause k);set(d:=ArithmeticClauseFormula.local_count(body r)).
   pose(D:=here (ArithmeticBoundedQuantifierBlocks.context d V G)
     (ArithmeticRelativeHornActions.matrix r R m H(Succ V)(invoke Tree xs))).
   apply(use k I _ (fun i=>d+i) Var).
   - intros A T;apply under,ArithmeticBoundedQuantifierBlocks.push,T.
   - intro j;eapply(ArithmeticRelativeHornArguments.argument _ r R m H (Succ V) Tree _ xs j);
     [unfold r,EquationProgram.clause;cbn [make body head];rewrite (same k I);reflexivity|exact D].
   - intros i o ys E;eapply(ArithmeticRelativeHornArguments.recursive_premise _ r R m H(Succ V)_ i o ys);
     [unfold r;rewrite inner;eapply TypingViews.query_length,E|unfold r;rewrite inner;eapply TypingViews.query_at,E|exact D].
   - intros i o ys E;eapply(ArithmeticRelativeHornArguments.external_premise _ r R m H(Succ V)_ i o ys);
     [unfold r;rewrite outer;eapply TypingViews.query_length,E|unfold r;rewrite outer;eapply TypingViews.query_at,E|exact D]. }
 change (branches (map EquationProgram.clause signed) G V R m H (Succ V) (invoke Tree xs) Z).
 revert each;generalize signed;induction l as [|k ks IH];intro E;[exact tt|].
 split;[apply E;left;reflexivity|apply IH;intros j K;apply E;right;exact K].
Qed.
Lemma child_decreases G k (K:In k signed) a i ys (row:nth_error(child k a)i=Some(Tree,ys)):
 derives G(Le(Succ(nth 1 ys Zero))(nth 1(fields k a)Zero)).
Proof.
 destruct k;repeat match goal with p:parent|-_=>destruct p end;destruct i as [|[|[|i]]];cbn in row;try discriminate;
 inversion row;subst;cbn [nth fields];first[apply ArithmeticPairDeductions.right_bound|
 eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|
 eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]].
Qed.
Definition child_hypothesis G k K a i ys parent P (row:nth_error(child k a)i=Some(Tree,ys))
 (code:derives G(Eq(nth 1(fields k a)Zero)parent))(prior:derives G(ArithmeticInductionSyntax.before P parent)):
 derives G(inst(nth 1 ys Zero)P):=ArithmeticPrefixRules.use_row G P parent _ prior
 (ArithmeticOrderDeductions.right_equality _ _ _ _ code (child_decreases G k K a i ys row)).
Print Assumptions cases.
Print Assumptions child_hypothesis.
