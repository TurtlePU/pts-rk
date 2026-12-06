(** Each original equality returns one raw checker and one six-rule table
    shared by all choices of its two erased endpoints. The four numbers
    are bounded by the digit assigned to that source occurrence. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition state (e a:nat->term) n x y:=And(model(a 0)(a 1)(Succ(a 0)))
 (And(TypingProgram.model(a 2)(a 1)(Succ(a 0))(a 3))(family e(a 2)(a 3)(a 2)n x y)).
Definition matrix:=state (fun i=>Var(7+i)) Var(Var 4)(Var 5)(Var 6).
Definition packet e z n x y:=locals 4 z matrix[n;x;y]e.
Lemma matrix_at e a n x y:RoundLogic.call matrix(front 4 a++[n;x;y])e=state e a n x y.
Proof. unfold matrix,state,RoundLogic.call;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,
 family_sub;unfold TypingProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;unfold family,Family.mapped,Family.branch,Family.pair,site;reflexivity. Qed.
Lemma small e z n x y:bounded(packet e z n x y).
Proof. apply locals_bounded,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply bounded_and;[|
 apply Family.small]]. apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded. Qed.
Lemma packet_sub e z n x y s:subst_formula s(packet e z n x y)=
 packet(RoundLogic.mapped(subst_term s)e)(subst_term s z)(subst_term s n)(subst_term s x)(subst_term s y).
Proof. unfold packet;rewrite locals_sub;reflexivity. Qed.
Lemma packet_ren e z n x y f:rename_formula f(packet e z n x y)=packet(RoundLogic.mapped(rn f)e)(rn f z)(rn f n)(rn f x)(rn f y).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma put G e a z n x y (bill:forall j,j<4->derives G(Le(a j)z))(rows:derives G(state e a n x y)):
 derives G(packet e z n x y).
Proof. eapply(RoundLogic.introduce _ 4 _ _ _ _ a);[exact bill|rewrite matrix_at;exact rows]. Qed.
Lemma take G e z n x y Z (P:derives G(packet e z n x y))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,(forall j,j<4->derives J(Le(a j)(rn f z)))->
 derives J(state(RoundLogic.mapped(rn f)e)a(rn f n)(rn f x)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ P);intros J f m a B row;cbn[map]in row;rewrite matrix_at in row;exact(use J f m a B row). Qed.
Print Assumptions put.
Print Assumptions take.
