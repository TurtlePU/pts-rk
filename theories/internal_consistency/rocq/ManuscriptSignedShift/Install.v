(** Install the literal destination clause. Two independently synthesized
    shifts of a transitivity midpoint agree by original Shift functionality. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftFunctionality ArithmeticCallArguments.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptProbeDepth Require DepthInstall.
From ManuscriptSignedShift Require Export Recipe.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Definition ext G a r x:=TypingViews.premises G(a 3)(Succ(a 2))(EquationProgram.syntax r x).
Ltac read p:=
 let h:=fresh "c" in pose proof(p 0 _ eq_refl)as h;
 try(let h:=fresh "c" in pose proof(p 1 _ eq_refl)as h);
 try(let h:=fresh "c" in pose proof(p 2 _ eq_refl)as h);
 try(let h:=fresh "c" in pose proof(p 3 _ eq_refl)as h).
Definition lhs G a j w (D:derives G(point a j w))(b:mode j<>Scoped):
 derives G(graph(a 6)(a 7)(cut j)(left j)(w 1)).
Proof. destruct j as [[| |] n d s t k];first[contradiction b;reflexivity|exact(and_left _ _ _(and_right _ _ _ D))]. Qed.
Definition rhs G a j w (D:derives G(point a j w))(b:mode j<>Scoped):
 derives G(graph(a 6)(a 7)(cut j)(right j)(w 2)).
Proof. destruct j as [[| |] n d s t k];first[contradiction b;reflexivity|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ D)))]. Qed.
Definition eqrow G a j w (D:derives G(point a j w))(b:mode j<>Scoped):
 derives G(raw(a 10)(a 11)(op(mode j))[Succ(depth j);w 0;w 1;w 2]).
Proof. destruct j as [[| |] n d s t k];first[contradiction b;reflexivity|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ D)))]. Qed.
Definition equation_size G a j w (D:derives G(point a j w))(b:mode j<>Scoped):derives G(Le(w 0)(bound(key j))).
Proof. destruct j as [[| |] n d s t k];first[contradiction b;reflexivity|exact(and_left _ _ _ D)]. Qed.
Ltac child:=match goal with d:derives _ (point _ _ _) |- _=>exact(eqrow _ _ _ _ d ltac:(discriminate)) end.
Lemma internal G a r x k w (F:derives G(setup a))(P:children G a(inputs r x k)w):
 derives G(EquationRows.rows(a 11)(Succ(a 10))(EquationProgram.child r(target r(x 0)w))).
Proof.
 cases r;read P;repeat first[apply DepthInstall.rows_cons|solve[apply eq_reflexivity]|solve[child]].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact(eqrow _ _ _ _ c0 ltac:(discriminate))].
 exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (shift_raw _ _ F)
 (lhs _ _ _ _ c0 ltac:(discriminate))(rhs _ _ _ _ c ltac:(discriminate))).
Qed.
Definition carry G a op xs (F:derives G(setup a))(D:derives G(raw(a 6)(a 7)op xs)):derives G(raw(a 8)(a 9)op xs):=
 copy _ _ _ _ _ _ _ (target_larger _ _ F)(shift_raw _ _ F)(target_raw _ _ F)D.
Lemma external G a r x k w (F:derives G(setup a))(O:ext G a r x)(P:children G a(inputs r x k)w):
 derives G(EquationRows.rows(a 9)(Succ(a 8))(EquationProgram.syntax r(target r(x 0)w))).
Proof.
 cases r;read P;repeat first[apply DepthInstall.rows_cons|solve[apply eq_reflexivity]|
 solve[eapply(carry _ _ _ _ F);match goal with h:derives _ (point _ _ _)|-_=>exact(and_right _ _ _ h)end]].
 eapply(shifted_substitution _ a(x 0)k(x 3)(x 2)(x 4));[exact F|exact(O 3 _ _ eq_refl)|
 exact(and_right _ _ _ c1)|exact(and_right _ _ _ c0)|exact(and_left _ _ _ c1)|exact(and_left _ _ _ c0)|exact(and_left _ _ _ c2)].
Qed.
Theorem install G a r x k w (F:derives G(setup a))(B:regs_fit G(a 0)r x)(H:heads_fit G(a 0)r x)
 (O:ext G a r x)(P:children G a(inputs r x k)w)(A:amounts G a r x k w):
 derives G(raw(a 10)(a 11)(EquationProgram.operation r)(EquationProgram.fields r(target r(x 0)w))).
Proof. exact(fst(EquationStorage.store _ _ _ _ _ _ _ _ (target_six _ _ F)(fund _ _ _ _ _ _ B F A)
 (six_room _ _ F)(internal _ _ _ _ _ _ F P)(external _ _ _ _ _ _ F O P))). Qed.
Print Assumptions install.
