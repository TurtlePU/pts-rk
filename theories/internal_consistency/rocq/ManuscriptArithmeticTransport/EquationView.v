(** Decode a written equality directly in the joint six-rule checker.
    Transitivity reads both physical children at their single shared midpoint. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticLogicalDeductions.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition equalities := [EquationProgram.refl;EquationProgram.reduce;EquationProgram.sym;EquationProgram.trans].
Lemma chosen : plan Tree TypingProgram.program (map EquationProgram.clause equalities).
Proof.
 cbn [TypingProgram.program TypingProgram.instructions EquationProgram.program EquationProgram.instructions equalities map List.app].
 repeat first [apply done|apply keep|eapply discard;[reflexivity|discriminate|]].
Qed.
Lemma children k : recursive (EquationProgram.clause k)=map EquationProgram.request (EquationProgram.child k Var).
Proof. destruct k;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;reflexivity. Qed.
Definition step_rules := [EquationProgram.contract;EquationProgram.left EquationProgram.pi;EquationProgram.right EquationProgram.pi;
 EquationProgram.left EquationProgram.lambda;EquationProgram.right EquationProgram.lambda;
 EquationProgram.left EquationProgram.app;EquationProgram.right EquationProgram.app].
Lemma chosen_steps : plan Context TypingProgram.program (map EquationProgram.clause step_rules).
Proof. cbn [TypingProgram.program TypingProgram.instructions EquationProgram.program EquationProgram.instructions step_rules map List.app].
 repeat first [apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma originals k : external (EquationProgram.clause k)=map EquationProgram.request (EquationProgram.syntax k Var).
Proof. destruct k;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;reflexivity. Qed.
Lemma decode G V R m H ks op xs Z (selection:plan op TypingProgram.program (map EquationProgram.clause ks))
 (same:forall k,In k ks -> EquationProgram.operation k=op)
 (M:derives G(TypingProgram.model V R m H)) (E:derives G(fact H (Succ V) op xs))
 (use:forall k,In k ks -> forall J f a,moves G J f ->
   (forall i,derives J(Eq(nth i (EquationProgram.fields k a) Zero)(rename_term f(nth i xs Zero)))) ->
   premises J (rename_term f H)(Succ(rename_term f V))(EquationProgram.child k a) ->
   premises J (rename_term f R)(rename_term f m)(EquationProgram.syntax k a) -> derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply run;[|eapply(prune _ _ _ selection);eapply member_instance;[exact M|exact(and_left _ _ _ E)|exact(and_right _ _ _ E)]].
 assert (each:forall k,In k ks -> branch (EquationProgram.clause k) G V R m H (Succ V) (invoke op xs) Z).
 { intros k I;unfold branch.
   set (r:=EquationProgram.clause k);set (b:=ArithmeticClauseFormula.local_count (body r)).
   pose (D:=here (ArithmeticBoundedQuantifierBlocks.context b V G)
     (ArithmeticRelativeHornActions.matrix r R m H (Succ V) (invoke op xs))).
   apply (use k I _ (fun i=>b+i) Var).
   - intros A U;apply under,ArithmeticBoundedQuantifierBlocks.push,U.
   - intro j;eapply (ArithmeticRelativeHornArguments.argument _ r R m H (Succ V) op _ xs j);[|exact D].
     unfold r,EquationProgram.clause;cbn [body ArithmeticCheckerProgram.make ArithmeticHornProofs.head];rewrite (same k I);reflexivity.
   - intros i o ys K;eapply (ArithmeticRelativeHornArguments.recursive_premise _ r R m H (Succ V) _ i o ys);
      [unfold r;rewrite children;eapply query_length,K|unfold r;rewrite children;eapply query_at,K|exact D].
   - intros i o ys K;eapply (ArithmeticRelativeHornArguments.external_premise _ r R m H (Succ V) _ i o ys);
      [unfold r;rewrite originals;eapply query_length,K|unfold r;rewrite originals;eapply query_at,K|exact D]. }
 assert (collect:forall ls,incl ls ks -> branches (map EquationProgram.clause ls) G V R m H (Succ V) (invoke op xs) Z).
 { induction ls as [|x ls ih];intro sub;[exact tt|split;[apply each,sub;left;reflexivity|apply ih;intros y h;apply sub;right;exact h]]. }
 apply collect;intros x h;exact h.
Qed.
Local Ltac opcode := intros k I;cbn in I;repeat destruct I as [<-|I];solve [reflexivity|contradiction].
Theorem inspect G V R m H n p x y Z (M:derives G(TypingProgram.model V R m H))
 (E:derives G(fact H (Succ V) Tree [n;p;x;y]))
 (use:forall k,In k equalities -> forall J f a, moves G J f ->
  (forall j,derives J(Eq (nth j (EquationProgram.fields k a) Zero) (rename_term f (nth j [n;p;x;y] Zero)))) ->
  TypingViews.premises J (rename_term f H) (Succ (rename_term f V)) (EquationProgram.child k a) ->
  derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply (decode _ _ _ _ _ equalities _ _ _ chosen);[opcode|exact M|exact E|].
 intros k I J f a mv fields child original;exact (use k I J f a mv fields child).
Qed.
Theorem inspect_step G V R m H n e x y Z (M:derives G(TypingProgram.model V R m H))
 (E:derives G(fact H (Succ V) Context [n;e;x;y]))
 (use:forall k,In k step_rules -> forall J f a,moves G J f ->
   (forall i,derives J(Eq(nth i (EquationProgram.fields k a) Zero)(rename_term f(nth i [n;e;x;y] Zero)))) ->
   premises J (rename_term f H)(Succ(rename_term f V))(EquationProgram.child k a) ->
   premises J (rename_term f R)(rename_term f m)(EquationProgram.syntax k a) -> derives J(rename_formula f Z)):derives G Z.
Proof. eapply (decode _ _ _ _ _ step_rules _ _ _ chosen_steps);[opcode|exact M|exact E|exact use]. Qed.
Print Assumptions inspect.
Print Assumptions inspect_step.
