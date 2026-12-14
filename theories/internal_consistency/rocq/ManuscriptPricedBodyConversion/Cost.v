(** Compare the child height with the cost of the old conversion data.
    Either comparison prices the same output key. *)
From ManuscriptPricedJoin Require Family Key.
From ManuscriptPricedErasure Require Price.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptPricedReturn Require Shell.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).
Definition digits h := Storage.steps 5 (Price.height h).
Definition side h := Add (Double.score h h) (Family.height(digits h)).
Definition bound c h q :=
 And(Imp(Le c(side h))(Le q(Q(Shell.height(side h)))))
    (Imp(Le(side h)c)(Le q(Q(Shell.height c)))).
Lemma bound_ren c h q f : rename_formula f(bound c h q)=bound(rename_term f c)(rename_term f h)(rename_term f q).
Proof. reflexivity. Qed.
Lemma erase G h : le G(Q(Price.height h))(Q(digits h)).
Proof. apply (Double.bump 5). Qed.
Lemma proof G h : le G(Q h)(Q(digits h)).
Proof. eapply transitive;[apply Double.mono,Price.below|apply erase]. Qed.
Lemma diagonal G h w (bw:le G w(Q(Price.height h))) : le G(unary ERefl w)(Q(digits h)).
Proof. exact(Key.paid (Key.unary_key ERefl(Key.field 0)) G (fun _=>w)(Price.height h)(fun _=>bw)). Qed.

Theorem charge G T Y c p a h (child:le G c(Q a))
 (first:le G T(Q(Double.score h h)))(last:le G Y(Q(Double.score h h)))
 (signed:le G p(Family.price(digits h))) : derives G(bound a h(Shell.key T Y c p)).
Proof.
 pose(lo:=Double.mono _ _ _(ArithmeticAdditionCancellation.extend_right G(Double.score h h)(Family.height(digits h)))).
 pose(hi:=Double.mono _ _ _(ArithmeticDigitBounds.extend_left G(Double.score h h)(Family.height(digits h)))).
 pose(t:=transitive _ _ _ _ first lo);pose(y:=transitive _ _ _ _ last lo);pose(e:=transitive _ _ _ _ signed hi).
 apply and_intro;apply imp_intro;apply Shell.charge.
 - pose(j:=Double.mono _ _ _ (here G(Le a(side h)))).
   exact(Conversion.cons_fit _ _ _ _ (under _ _ _ t)(Conversion.cons_fit _ _ _ _ (under _ _ _ y)
    (Conversion.cons_fit _ _ _ _ (transitive _ _ _ _ (under _ _ _ child)j)
    (Conversion.cons_fit _ _ _ _ (under _ _ _ e)(Conversion.nil_fit _ _))))).
 - pose(j:=Double.mono _ _ _ (here G(Le(side h)a))).
   pose(lift:=fun v (p0:le G v(Q(side h)))=>transitive _ _ _ _ (under _ _ _ p0)j).
   exact(Conversion.cons_fit _ _ _ _ (lift _ t)(Conversion.cons_fit _ _ _ _ (lift _ y)
    (Conversion.cons_fit _ _ _ _ (under _ _ _ child)(Conversion.cons_fit _ _ _ _ (lift _ e)(Conversion.nil_fit _ _))))).
Qed.
Print Assumptions charge.
