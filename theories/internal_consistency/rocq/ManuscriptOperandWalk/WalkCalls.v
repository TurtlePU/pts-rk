From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticCallArguments.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedShift Require RawBuild.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandInsertion Require TelescopePrice.
From ManuscriptOperandWeakening Require Result Install Conversion.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptOperandWalk Require Export WalkInduction WalkState WalkGoal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _) end.
Definition base_room G p(S:support G p):derives G(Le(p 17)(p 6)).
Proof. eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|exact(address_room S)]. Qed.
Definition physical G p(S:support G p)t(h:derives G(Le t(p 0))):derives G(Le t(p 6)).
Proof. exact(transitive _ _ _ _ (RawBuild.original_reg _ _ _ h)(RawBuild.reg_room _ (bank p)(base _ _(funds S)))). Qed.
Definition ctx_fields G p n D E k F L(S:support G p)(depth:derives G(Le n(p 0)))(state:derives G(frame p n D E k F L)):
 derives G(And(Le F(p 17))(Le L(p 17))).
Proof. pose(b:=TelescopePrice.fields G(p 16)n F L(transitive _ _ _ _ depth(source_room S)) ltac:(part state)).
 apply and_intro;eapply transitive;first[exact(and_left _ _ _ b)|exact(and_right _ _ _ b)|exact(context_room S)]. Qed.
Record task G p k a w:Type:={ origin:site G p k a; request:derives G(inputs p(coordinates k a)w) }.
Arguments origin {_ _ _ _ _}. Arguments request {_ _ _ _ _}.
Lemma changed_input p k a w f(hk:In k types):rename_formula f(inputs p(coordinates k a)w)=
 inputs(mapped(rn f)p)(coordinates k(mapped(rn f)a))(mapped(rn f)w).
Proof. unfold inputs,CertificateLabels.row,graph,raw;cbn[rename_formula];rewrite frame_ren,!fact_rename;cbn[map];rewrite !coordinates_ren by exact hk;reflexivity. Qed.
Lemma changed_output p k a w f(hk:In k types):rename_formula f(answer p(coordinates k a)w)=
 answer(mapped(rn f)p)(coordinates k(mapped(rn f)a))(mapped(rn f)w).
Proof. unfold answer;rewrite Result.proof_ren;cbn[rename_term];rewrite !coordinates_ren by exact hk;reflexivity. Qed.
Definition moved G J p k a w f(m:moves G J f)(t:task G p k a w):task J(mapped(rn f)p)k(mapped(rn f)a)(mapped(rn f)w).
Proof. constructor;[exact(carry _ _ _ _ _ _ m(origin t))|pose proof(m _ (request t))as r;rewrite changed_input in r by exact(licensed(origin t));exact r]. Defined.
Definition context G p k a w(t:task G p k a w):derives G(frame p(a 0)(a 1)(a 2)(w 1)(w 2)(w 3)).
Proof. pose(h:=and_left _ _ _(request t));pose(m:=licensed(origin t));destruct k;cbn in m;try solve[exfalso;intuition discriminate];exact h. Qed.
Definition marks G p k a w(t:task G p k a w):derives G(CertificateLabels.row(p 12)(p 13)(coordinates k a 0)(w 4)).
Proof. exact(and_left _ _ _(and_right _ _ _(request t))). Qed.
Definition subject G p k a w(t:task G p k a w):derives G(graph(p 6)(p 7)(w 1)(coordinates k a 4)(w 5)).
Proof. part(request t). Qed.
Definition labels G p k a w(t:task G p k a w):derives G(graph(p 6)(p 7)(w 1)(w 4)(w 6)).
Proof. part(request t). Qed.
Definition classifier G p k a w(t:task G p k a w):derives G(graph(p 6)(p 7)(w 1)(coordinates k a 5)(w 7)).
Proof. part(request t). Qed.
Arguments context {_ _ _ _ _}. Arguments marks {_ _ _ _ _}. Arguments subject {_ _ _ _ _}. Arguments labels {_ _ _ _ _}. Arguments classifier {_ _ _ _ _}.
Definition fits G p k a w (t:task G p k a w):Install.fit G(p 6)[Succ(a 0);w 2;w 3;w 5;w 6;w 7;coordinates k a 6].
Proof.
 pose(S:=services(origin t));pose(h:=licensed(origin t)).
 assert(n:derives G(Le(a 0)(p 0)))by(apply(locals(origin t));destruct k;cbn in h;try solve[exfalso;intuition discriminate];cbn;lia).
 pose(dl:=ctx_fields _ _ _ _ _ _ _ _ S n(context t)).
 collect;first[exact(RawBuild.degree_room _ (bank p) _ (base _ _(funds S))n)|
 exact(transitive _ _ _ _ (and_left _ _ _ dl)(base_room _ _ S))|exact(transitive _ _ _ _ (and_right _ _ _ dl)(base_room _ _ S))|
 exact(ShiftFrame.field _ _ _ _ _ 2(subject t))|exact(ShiftFrame.field _ _ _ _ _ 2(labels t))|exact(ShiftFrame.field _ _ _ _ _ 2(classifier t))|
 exact(physical _ _ S _ (Workspace.field _ _ _ _ _ 6(source_row(origin t))))].
Qed.
Arguments fits {_ _ _ _ _}.
Theorem invoke G p x k F L h u v U (S:support G p)(I:derives G(goal p x))(depth:derives G(Le(x 1)(p 0)))
 (state:derives G(frame p(x 1)(x 2)(x 3)k F L))(label:derives G(CertificateLabels.row(p 12)(p 13)(x 0)h))
 (s1:derives G(graph(p 6)(p 7)k(x 4)u))(s2:derives G(graph(p 6)(p 7)k h v))(s3:derives G(graph(p 6)(p 7)k(x 5)U)):
 derives G(Result.proof_at(p 14)(p 15)(p 10)(p 11)(Succ(x 1))F L(x 0)u v U(x 6)).
Proof.
 pose(b:=ctx_fields _ _ _ _ _ _ _ _ S depth state).
 apply(read G p x(data k F L h u v U)I(eq_reflexivity _ _)).
 - intros [|[|[|[|[|[|[|[|i]]]]]]]] lt;try lia;first[apply zero|exact(ShiftFrame.field _ _ _ _ _ 0 s1)|
 exact(transitive _ _ _ _ (and_left _ _ _ b)(base_room _ _ S))|exact(transitive _ _ _ _ (and_right _ _ _ b)(base_room _ _ S))|
 exact(ShiftFrame.field _ _ _ _ _ 1 s2)|exact(ShiftFrame.field _ _ _ _ _ 2 s1)|exact(ShiftFrame.field _ _ _ _ _ 2 s2)|exact(ShiftFrame.field _ _ _ _ _ 2 s3)].
 - unfold inputs;repeat first[exact state|exact label|exact s1|exact s2|exact s3|apply and_intro].
Qed.
