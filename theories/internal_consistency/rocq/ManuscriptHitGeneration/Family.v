(** Codomain comparison at the depth of the principal body. Witness order is
    the erasure of the principal family, the caller erasure and the signed key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition rows V H n B D b d e:=And(fact H(Succ V)Code[Succ n;B;b])
 (And(fact H(Succ V)Code[Succ n;D;d])(fact H(Succ V)Tree[Succ n;e;b;d])).
Definition template:=rows(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 0)(Var 1)(Var 2).
Definition packet V H n B D:=locals 3 V template[V;H;n;B;D](fun _=>Zero).
Definition comparison V H n B D:=Or(Eq B D)(packet V H n B D).
Lemma packet_ren V H n B D f:rename_formula f(packet V H n B D)=packet(rn f V)(rn f H)(rn f n)(rn f B)(rn f D).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma comparison_ren V H n B D f:rename_formula f(comparison V H n B D)=comparison(rn f V)(rn f H)(rn f n)(rn f B)(rn f D).
Proof. unfold comparison;cbn [rename_formula];rewrite packet_ren;reflexivity. Qed.
Lemma at_fields a V H n B D:
 RoundLogic.call template(front 3 a++[V;H;n;B;D])(fun _=>Zero)=rows V H n B D(a 0)(a 1)(a 2).
Proof. unfold RoundLogic.call,template,rows;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma put G V H n B D b d e (left:derives G(fact H(Succ V)Code[Succ n;B;b]))
 (right:derives G(fact H(Succ V)Code[Succ n;D;d]))(signed:derives G(fact H(Succ V)Tree[Succ n;e;b;d])):
 derives G(comparison V H n B D).
Proof.
 apply or_right;apply(RoundLogic.introduce _ _ _ _ _ _ (fun j=>nth j[b;d;e]Zero)).
 - intros [|[|[|j]]] small;try lia;first[exact(Workspace.field _ _ _ _ _ 2 left)|exact(Workspace.field _ _ _ _ _ 2 right)|
   exact(Workspace.field _ _ _ _ _ 1 signed)].
 - rewrite at_fields;exact(and_intro _ _ _ left(and_intro _ _ _ right signed)).
Qed.
Theorem open_signed G V H n B D Z (known:derives G(packet V H n B D))
 (use:forall J f,moves G J f->forall b d e,
 derives J(fact(rn f H)(Succ(rn f V))Code[Succ(rn f n);rn f B;b])->
 derives J(fact(rn f H)(Succ(rn f V))Code[Succ(rn f n);rn f D;d])->
 derives J(fact(rn f H)(Succ(rn f V))Tree[Succ(rn f n);e;b;d])->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ _ _ _ _ _ _ known);intros J f m a fits data.
 change(derives J(RoundLogic.call template(front 3 a++[rn f V;rn f H;rn f n;rn f B;rn f D])(fun _=>Zero)))in data;rewrite at_fields in data.
 exact(use _ _ m _ _ _ (and_left _ _ _ data)(and_left _ _ _(and_right _ _ _ data))(and_right _ _ _(and_right _ _ _ data))).
Qed.
Lemma bounded_comparison V H n B D:bounded(comparison V H n B D).
Proof. apply bounded_or;[constructor|apply locals_bounded];unfold template,rows;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Print Assumptions open_signed.
