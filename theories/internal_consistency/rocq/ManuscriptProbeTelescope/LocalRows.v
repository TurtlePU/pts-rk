(** Inspect the original local assignment as well as its physical premises. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticPositiveClosureSyntax ArithmeticCallSyntax ArithmeticLogicalDeductions ArithmeticEquality.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows.
From PTSrk.SelfConsistency Require Import ArithmeticClauseAssignments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Theorem inspect G V R m H ks op xs Z (plan0:plan op TypingProgram.program (map TypingProgram.clause ks))
 (same:family ks op) (M:derives G (TypingProgram.model V R m H)) (P:derives G (fact H (Succ V) op xs))
 (use:forall k,In k ks -> forall J f a, moves G J f ->
   (forall j,j<TypingRows.arity k -> derives J (Le (a j) (rename_term f V))) ->
   (forall j,derives J (Eq (nth j (snd (head_row k a)) Zero) (rename_term f (nth j xs Zero)))) ->
   TypingViews.premises J (rename_term f H) (Succ (rename_term f V)) (recursive_rows k a) ->
   TypingViews.premises J (rename_term f R) (rename_term f m) (original k a) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply run; [|eapply (prune _ _ _ plan0);eapply member_instance;
   [exact M|exact (and_left _ _ _ P)|exact (and_right _ _ _ P)]].
 assert (each:forall k,In k ks -> branch (TypingProgram.clause k) G V R m H (Succ V) (invoke op xs) Z).
 { intros k I;unfold branch.
   set (r:=TypingProgram.clause k);set (n:=ArithmeticClauseFormula.local_count (body r)).
   pose (D:=here (ArithmeticBoundedQuantifierBlocks.context n V G)
    (ArithmeticRelativeHornActions.matrix r R m H (Succ V) (invoke op xs))).
   apply (use k I _ (fun i=>n+i) Var).
   - intros A T;apply under,ArithmeticBoundedQuantifierBlocks.push,T.
   - intros j small;apply under,ArithmeticClauseAssignments.variable_bound;unfold n,r;rewrite TypingRows.width;exact small.
   - intro j;eapply (ArithmeticRelativeHornArguments.argument _ r R m H (Succ V) op _ xs j);
     [unfold r,TypingProgram.clause;cbn [body make head]; rewrite (same k I);reflexivity|exact D].
   - intros i o ys E;eapply (ArithmeticRelativeHornArguments.recursive_premise _ r R m H (Succ V) _ i o ys);
     [unfold r;rewrite inner;eapply query_length,E|unfold r;rewrite inner;eapply query_at,E|exact D].
   - intros i o ys E;eapply (ArithmeticRelativeHornArguments.external_premise _ r R m H (Succ V) _ i o ys);
     [unfold r;rewrite outer;eapply query_length,E|unfold r;rewrite outer;eapply query_at,E|exact D]. }
 assert (collect : forall vs, (forall k, In k vs -> branch (TypingProgram.clause k) G V R m H (Succ V) (invoke op xs) Z) ->
    branches (map TypingProgram.clause vs) G V R m H (Succ V) (invoke op xs) Z).
 { induction vs as [|k vs IH];intro get;[exact tt|]. split;[apply get;left;reflexivity|].
   apply IH;intros j I;apply get;right;exact I. }
 exact (collect ks each).
Qed.
Print Assumptions inspect.
