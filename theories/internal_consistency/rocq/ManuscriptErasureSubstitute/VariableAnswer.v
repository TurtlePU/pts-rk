(** The variable constructor returns the joint bounded conclusion. Its erased
    substitution is constructed from scope, including when the index is above
    the cutoff and both endpoints change to the predecessor. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticRawSubstitutionModelSyntax ArithmeticTermTowerBounds ArithmeticExistingRawSubstitution ArithmeticArgumentPruning.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites Answer RawAnswer.
From ManuscriptErasureSubstitute Require VariableRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.

Theorem variable G B S W R V H n k u w a i t
 (scopes:derives G(model B S(Succ B))) (raw:derives G(model W R(Succ W)))
 (six:derives G(TypingProgram.model V R(Succ W)H))
 (space:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))
 (price:derives G(Le(Workspace.price W)V))
 (arg_scope:derives G(scoped B S n w)) (var_scope:derives G(scoped B S(Succ n)(var a)))
 (cut:derives G(Le k n)) (depth:derives G(Le n W)) (grade:derives G(Le i n))
 (digit:derives G(original W R Natural[a;i])) (arg:derives G(erases V H n u w))
 (full:derives G(sub W R k u(var a)t)):
 derives G(Answer.result W R V H n k w(var a)t).
Proof.
 pose(out:=ArithmeticExistingRawSubstitution.construct G B S W R n k w(var a) scopes raw space arg_scope var_scope cut).
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ out);intros J f y mv bound erased.
 rewrite Answer.result_ren. unfold TypingProgram.var in erased|-*;rewrite ArithmeticArgumentPruning.unary_rename in erased|-*.
 pose proof(mv _ full)as fs;unfold sub,original in fs;rewrite fact_rename in fs;cbn [List.map]in fs;unfold TypingProgram.var in fs;rewrite ArithmeticArgumentPruning.unary_rename in fs.
 pose proof(mv _ raw)as r;rewrite model_rename in r.
 pose proof(mv _ six)as s;rewrite model_ren in s.
 pose proof(mv _ price)as p;cbn [rename_formula]in p;unfold Workspace.price in p;rewrite ArithmeticTermTowerBounds.iterate_rename in p.
 pose proof(mv _ digit)as d;unfold original in d;rewrite fact_rename in d;cbn [List.map]in d.
 pose proof(mv _ arg)as e;rewrite erases_ren in e.
 apply(Answer.put _ _ _ _ _ _ _ _ _ _ _ erased).
 exact(VariableRows.map J _ _ _ _ _ _ _ _ _ _ _ _ r s p (mv _ depth)(mv _ cut)(mv _ grade)d e fs erased).
Qed.
Print Assumptions variable.
