(** The three witnesses occupy the same six-rule table. The witness bound
    remains the allocated price even when the recipient is larger. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.

Definition contents X K n T Y t y p :=
 And (erases X K n T t) (And (erases X K n Y y) (SignedRows.row X K n p t y)).
Definition matrix (a : env) := contents (a 3) (a 4) (a 5) (a 6) (a 7) (a 0) (a 1) (a 2).
Definition result cap X K n T Y := locals 3 cap (matrix Var) [X;K;n;T;Y] (fun _=>Zero).
Lemma matrix_sub a f : subst_formula f (matrix a) = matrix (mapped (subst_term f) a).
Proof. unfold matrix,contents,erases,SignedRows.row; cbn [subst_formula]; rewrite !fact_subst; reflexivity. Qed.
Lemma result_ren cap X K n T Y f : rename_formula f (result cap X K n T Y) =
 result (rn f cap) (rn f X) (rn f K) (rn f n) (rn f T) (rn f Y).
Proof. unfold result; rewrite locals_ren; reflexivity. Qed.
Lemma small cap X K n T Y : bounded (result cap X K n T Y).
Proof. apply locals_bounded,bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma put G cap X K n T Y t y p
 (bt:derives G(Le t cap))(by':derives G(Le y cap))(bp:derives G(Le p cap))
 (ct:derives G(erases X K n T t))(cy:derives G(erases X K n Y y))
 (tr:derives G(SignedRows.row X K n p t y)): derives G(result cap X K n T Y).
Proof.
 apply(introduce G 3 cap (matrix Var) [X;K;n;T;Y] (fun _=>Zero) (fields[t;y;p](fun _=>Zero))).
 - intros [|[|[|i]]] bound;cbn [fields];try lia;assumption.
 - unfold RoundLogic.call;rewrite matrix_sub;exact(and_intro _ _ _ ct(and_intro _ _ _ cy tr)).
Qed.
Lemma take G cap X K n T Y Z (got:derives G(result cap X K n T Y))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall t y p,
 derives J(Le t(rn f cap))->derives J(Le y(rn f cap))->derives J(Le p(rn f cap))->
 derives J(erases(rn f X)(rn f K)(rn f n)(rn f T)t)->
 derives J(erases(rn f X)(rn f K)(rn f n)(rn f Y)y)->
 derives J(SignedRows.row(rn f X)(rn f K)(rn f n)p t y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(eliminate _ 3 _ (matrix Var) _ _ _ got);intros J f m v b row.
 unfold RoundLogic.call in row;rewrite matrix_sub in row.
 apply(use J f m (v 0)(v 1)(v 2));try (apply b;lia).
 - exact(and_left _ _ _ row).
 - exact(and_left _ _ _(and_right _ _ _ row)).
 - exact(and_right _ _ _(and_right _ _ _ row)).
Qed.
Print Assumptions take.
