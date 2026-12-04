(** A chosen original proof, with its own height in the receiving depth table. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition body Q R V H j cap p h:=
 And(fact R(Succ Q)Tree[p;j])(And(Depth.tree V H p h)(Le h cap)).
Definition template:=body(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 0)(Var 1).
Definition pack Q R V H j cap:=RoundLogic.locals 2(Add Q cap)template[Q;R;V;H;j;cap](fun _=>Zero).
Lemma fields Q R V H j cap w:RoundLogic.call template(RoundLogic.front 2 w++[Q;R;V;H;j;cap])(fun _=>Zero)=
 body Q R V H j cap(w 0)(w 1).
Proof. unfold RoundLogic.call,template,body,Depth.tree,Depth.row;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma ren Q R V H j cap f:rename_formula f(pack Q R V H j cap)=pack(rn f Q)(rn f R)(rn f V)(rn f H)(rn f j)(rn f cap).
Proof. unfold pack;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma bounded_pack Q R V H j cap:bounded(pack Q R V H j cap).
Proof. apply RoundLogic.locals_bounded;unfold template,body,Depth.tree,Depth.row;
 repeat first[apply fact_bounded|apply bounded_and|constructor]. Qed.
Theorem put G Q R V H j cap p h (raw:derives G(fact R(Succ Q)Tree[p;j]))
 (depth:derives G(Depth.tree V H p h))(bound:derives G(Le h cap)):derives G(pack Q R V H j cap).
Proof.
 pose(w:=fun i=>match i with 0=>p|_=>h end).
 eapply(RoundLogic.introduce G 2 _ template _ _ w).
 - intros [|[|i]] ok;try lia;eapply transitive;
   [exact(Workspace.field _ _ _ _ _ 0 raw)|apply ArithmeticAdditionCancellation.extend_right|exact bound|apply ArithmeticDigitBounds.extend_left].
 - rewrite fields;exact(and_intro _ _ _ raw(and_intro _ _ _ depth bound)).
Qed.
Theorem take G Q R V H j cap Z (proof:derives G(pack Q R V H j cap))
 (use:forall J f p h,mv G J f->derives J(fact(rn f R)(Succ(rn f Q))Tree[p;rn f j])->
 derives J(Depth.tree(rn f V)(rn f H)p h)->derives J(Le h(rn f cap))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RoundLogic.eliminate _ 2 _ template _ _ _ proof);intros J f m w b data;
 cbn[map]in data;rewrite fields in data;
 exact(use J f (w 0)(w 1)m(and_left _ _ _ data)(and_left _ _ _(and_right _ _ _ data))(and_right _ _ _(and_right _ _ _ data))).
Qed.
Print Assumptions put.
Print Assumptions take.
