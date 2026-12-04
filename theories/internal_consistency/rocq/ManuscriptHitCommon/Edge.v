(** Conversion of full subjects is a signed equation between their actual
    erasures. All three witnesses reside in the same six-rule table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Definition code V H n s l := fact H(Succ V)Code[n;s;l].
Definition tree V H n e l r := fact H(Succ V)Tree[n;e;l;r].
Definition rows V H n s t l r e := And(code V H n s l)(And(code V H n t r)(tree V H n e l r)).
Definition matrix (a:env) := rows(a 3)(a 4)(a 5)(a 6)(a 7)(a 0)(a 1)(a 2).
Lemma matrix_sub a sigma:subst_formula sigma(matrix a)=matrix(mapped(subst_term sigma)a).
Proof. unfold matrix,rows,code,tree;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Definition path V H n s t := locals 3 V(matrix Var)[V;H;n;s;t](fun _=>Zero).
Lemma path_ren V H n s t f:rename_formula f(path V H n s t)=path(rn f V)(rn f H)(rn f n)(rn f s)(rn f t).
Proof. unfold path;rewrite locals_ren;reflexivity. Qed.
Lemma path_sub V H n s t f:subst_formula f(path V H n s t)=
 path(subst_term f V)(subst_term f H)(subst_term f n)(subst_term f s)(subst_term f t).
Proof. unfold path;rewrite locals_sub;reflexivity. Qed.
Lemma small V H n s t:bounded(path V H n s t).
Proof. apply(locals_bounded 3 V(matrix Var)[V;H;n;s;t](fun _=>Zero));
 apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma put G V H n s t l r e (left:derives G(code V H n s l))(right:derives G(code V H n t r))
 (signed:derives G(tree V H n e l r)):derives G(path V H n s t).
Proof.
 apply(introduce G 3 V(matrix Var)[V;H;n;s;t](fun _=>Zero)(fields[l;r;e](fun _=>Zero))).
 - intros [|[|[|i]]] h;try lia;first[exact(Workspace.field _ _ _ _ _ 2 left)|
    exact(Workspace.field _ _ _ _ _ 2 right)|exact(Workspace.field _ _ _ _ _ 1 signed)].
 - unfold RoundLogic.call;rewrite (matrix_sub Var);exact(and_intro _ _ _ left(and_intro _ _ _ right signed)).
Qed.
Lemma read G V H n s t Z (got:derives G(path V H n s t))
 (use:forall J f,mv G J f->forall l r e,derives J(code(rn f V)(rn f H)(rn f n)(rn f s)l)->
 derives J(code(rn f V)(rn f H)(rn f n)(rn f t)r)->derives J(tree(rn f V)(rn f H)(rn f n)e l r)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 apply(eliminate G 3 V(matrix Var)[V;H;n;s;t](fun _=>Zero)Z got);intros J f m v _ result.
 unfold RoundLogic.call in result;rewrite (matrix_sub Var) in result. pose(tail:=and_right _ _ _ result).
 exact(use J f m(v 0)(v 1)(v 2)(and_left _ _ _ result)(and_left _ _ _ tail)(and_right _ _ _ tail)).
Qed.
Theorem move G W R V H L K U P S N n s t (lower:Models.models G W R V H L K)
 (upper:Receiver.worlds G U P S N)(inc:Receiver.covers G W V L U)
 (got:derives G(path V H n s t)):derives G(path U S n s t).
Proof.
 eapply(read _ _ _ _ _ _ _ got);intros J f m l r e left right signed;rewrite path_ren.
 pose(copy:=fun op xs=>Receiver.six_row J _ _ _ _ _ _ _ _ _ _ op xs
   (Models.move _ _ _ _ _ _ _ _ _ m lower)(Models.move _ _ _ _ _ _ _ _ _ m upper)
   (Receiver.move _ _ _ _ _ _ _ m inc)).
 exact(put J _ _ _ _ _ l r e(copy _ _ left)(copy _ _ right)(copy _ _ signed)).
Qed.
Print Assumptions put.
Print Assumptions read.
