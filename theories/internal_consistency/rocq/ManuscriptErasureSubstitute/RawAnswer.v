(** Obtain the original erased substitution from the two six-rule erasures.
    The argument may live in a different donor from the body. This allows its
    donor to grow when a binder shifts the argument. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax ArithmeticSourceModelWitnesses
 ArithmeticLogicalDeductions.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.

Definition donor G V H W R B :=
 (derives G (TypingProgram.model V R (Succ W) H) * derives G (model W R (Succ W)) *
  derives G (Le W B) * derives G (Le (Workspace.price V) B))%type.

Theorem construct G V H W R J K X Y B S U P n k u w t a
 (operand:donor G V H W R B) (source:donor G J K X Y B)
 (scopes:derives G (model B S (Succ B))) (digits:derives G (Le (AgreementScope.scope_width 5) B))
 (raw:derives G (model U P (Succ U))) (room:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target B) U))
 (cut:derives G (Le k n)) (arg:derives G (erases V H n u w)) (body:derives G (erases J K (Succ n) t a)) :
 derives G (ArithmeticExistingRawSubstitution.result U P k w a).
Proof.
 destruct operand as [[[am ar] ai] ap], source as [[[bm br] bi] bp].
 exact (ArithmeticExistingRawSubstitution.construct G B S U P n k w a scopes raw room
   (Scope.scope G V H W R B S am ar scopes ai ap digits n u w arg)
   (Scope.scope G J K X Y B S bm br scopes bi bp digits (Succ n) t a body) cut).
Qed.

Definition with_output G U P k w a Z (d:derives G (ArithmeticExistingRawSubstitution.result U P k w a))
 (use:forall J f y, moves G J f -> derives J (Le y (rn f U)) ->
   derives J (sub (rn f U) (rn f P) (rn f k) (rn f w) (rn f a) y) -> derives J (rename_formula f Z)) : derives G Z.
Proof. eapply ex_elim;[exact d|]. apply(use _ S (Var 0));[intros A D;apply under,renaming,D|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Print Assumptions construct.
