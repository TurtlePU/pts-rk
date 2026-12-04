(** View the erasure of a selected product and the independently selected
    erasure of its raw body using the same full, zero-tagged body code. *)
From Stdlib Require Import List Lia.
From AgreementIntegration Require AgreementProductView.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunctionViews.
From ManuscriptSourceCoherence Require UntaggedNodes UntaggedFunction UntaggedView.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation prod0:=(TypingProgram.prod(nc 0)(nc 0)).
Local Abbreviation code V H n t y:=(fact H(Succ V)Code[n;t;y]).
Definition data V H n u s A B:=And(code V H n(prod0 A B)u)(code V H(Succ n)B s).
Definition matrix:=data(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 0)(Var 1).
Definition view m V H n u s:=RoundLogic.locals 2 m matrix[V;H;n;u;s](fun _=>Zero).
Lemma matrix_at V H n u s a:RoundLogic.call matrix(RoundLogic.front 2 a++[V;H;n;u;s])(fun _=>Zero)=data V H n u s(a 0)(a 1).
Proof. unfold RoundLogic.call,matrix,data;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma moved m V H n u s f:rename_formula f(view m V H n u s)=view(rn f m)(rn f V)(rn f H)(rn f n)(rn f u)(rn f s).
Proof. unfold view;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G m V H n u s A B (a:derives G(Le A m))(b:derives G(Le B m))
 (p:derives G(code V H n(prod0 A B)u))(c:derives G(code V H(Succ n)B s)):derives G(view m V H n u s).
Proof. pose(reg:=fun i=>nth i[A;B]Zero).
 eapply(RoundLogic.introduce _ _ _ _ _ _ reg);[intros [|[|i]] hi;try lia;assumption|rewrite matrix_at;apply and_intro;assumption].
Qed.
Lemma take G m V H n u s Z (D:derives G(view m V H n u s))
 (use:forall J f A B,mv G J f->derives J(data(rn f V)(rn f H)(rn f n)(rn f u)(rn f s)A B)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply RoundLogic.eliminate;[exact D|];intros J f m' a _ rows;cbn[map]in rows;rewrite matrix_at in rows.
 exact(use _ _ _ _ m' rows). Qed.
Theorem selected G e n x y v u h s (tables:derives G(Sites.tables e))
 (parent:derives G(Sites.site e n(pi x y)v u))(body:derives G(Sites.site e(Succ n)y h s)):
 derives G(view(e 0)(e 4)(e 5)n u s).
Proof.
 eapply(UntaggedNodes.binary_node G(e 0)(e 1)ArithmeticBinaryConstructors.PiNode x y v _
 (and_left _ _ _ tables)(and_left _ _ _ parent));intros J f A B m L R E;rewrite moved.
 pose proof(m _ tables)as T;rewrite Sites.tables_ren in T.
 pose proof(m _ (and_left _ _ _ body))as raw;rewrite UntaggedView.row_ren in raw.
 pose(same:=UntaggedFunction.unique _ _ _ _ _ _ _ _ (and_left _ _ _ T)(and_left _ _ _ T)raw R).
 pose proof(m _ (and_left _ _ _(and_right _ _ _ body)))as b;pose proof(m _ (and_left _ _ _(and_right _ _ _ parent)))as p;
 rewrite fact_rename in b,p.
 eapply(put _ _ _ _ _ _ _ A B);[exact(Payment.within _ _ _ _ _ 1 L)|exact(Payment.within _ _ _ _ _ 1 R)| |].
 - eapply ErasureFunctionViews.transport_input;[apply eq_reflexivity|exact(symmetry _ _ _ E)|exact p].
 - eapply ErasureFunctionViews.transport_input;[apply eq_reflexivity|exact same|exact b].
Qed.
Print Assumptions selected.
