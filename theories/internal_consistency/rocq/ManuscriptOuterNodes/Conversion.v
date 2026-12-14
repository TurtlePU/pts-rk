(** Conversion reuses the actual original classifier equation. The
    subject comparison comes from the child on exactly the same pass. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace DegreeProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassCertificateCost Require Composition Renewal Double.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptOuterWalk Require Answer.
From ManuscriptOuterNodes Require Board.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition key(a:env):=node CConversion[a 3;a 4;a 5;a 6].
Lemma key_ren a f:rn f(key a)=key(act f a).
Proof. apply(LabelViews.code_ren CConversion [a 3;a 4;a 5;a 6]). Qed.
Lemma funding_ren e f:rename_formula f(RoundBudget.funding e)=RoundBudget.funding(act f e).
Proof. rewrite <-(RoundBudget.fund_sub e),ArithmeticFormulaActions.rename_subst_formula,RoundBudget.fund_sub;reflexivity. Qed.
Definition kids G e a:=premises G(e 13)(Succ(e 12))(recursive_rows TypingProgram.conversion a).
Definition source e (a:env) h:=HitTyping.incoming e(a 0)(a 1)(a 2)(key a)(a 7)h(a 4)(a 8).
Lemma source_ren e a h f:rename_formula f(source e a h)=source(act f e)(act f a)(rn f h).
Proof. unfold source,HitTyping.incoming,CertificateLabels.paired,CertificateLabels.row,typed;cbn[rename_formula];
 rewrite !fact_rename;cbn [map];rewrite key_ren;reflexivity. Qed.
Lemma kids_move G J f e a (m:moves G J f)(rows:kids G e a):kids J(act f e)(act f a).
Proof. intros [|[|[|[|i]]]] op xs hit;cbn in hit;try(destruct i;discriminate);injection hit as <- <-;
 first[exact(ltac:(pose proof(m _ (rows 0 _ _ eq_refl))as p;rewrite fact_rename in p;exact p))|
 exact(ltac:(pose proof(m _ (rows 1 _ _ eq_refl))as p;rewrite fact_rename in p;exact p))|
 exact(ltac:(pose proof(m _ (rows 2 _ _ eq_refl))as p;rewrite fact_rename in p;exact p))|
 exact(ltac:(pose proof(m _ (rows 3 _ _ eq_refl))as p;rewrite fact_rename in p;exact p))]. Qed.
Theorem write G e a h x y count q l r ep
 (m:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (old:derives G(source e a h))(pass:derives G(HitTyping.pass e(a 7)h x y count))(guards:kids G e a)
 (answer:derives G(Answer.rows e(a 0)(a 1)(a 2)(a 5)(a 7)x y(a 3)(a 8)q l r ep)):
 derives G(Answer.result e(a 0)(a 1)(a 2)(key a)(a 7)x y(a 4)(a 8)).
Proof.
 pose(orig:=and_left _ _ _ old). pose(v:=Board.old_v G e fund).
 pose(small:=fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i orig)(Board.old_raw G e fund)).
 pose(raw:=fun i=>Settings.field G e _ _ i m pass).
 pose(cop:=Board.copied G e m).
 pose(prev:=and_left _ _ _ answer). pose(edge:=and_left _ _ _(and_right _ _ _ answer)).
 pose(cost:=and_right _ _ _(and_right _ _ _ answer)).
 pose(cap:=fun j i op xs (atrow:nth_error(recursive_rows TypingProgram.conversion a)j=Some(op,xs))=>
  transitive _ _ _ _ (Workspace.field _ _ _ _ _ i(guards j _ _ atrow))v).
 pose(t:=CertificateJoin.conversion_code(a 3)(a 4)q(a 6)).
 assert(bill:derives G(Composition.ticket(e 20)(key a)t)).
 { apply Renewal.conversion;[exact(cap 1 1 _ _ eq_refl)|exact(cap 2 1 _ _ eq_refl)|exact(and_left _ _ _ cost)|].
   eapply transitive;[exact(cap 3 1 _ _ eq_refl)|apply Composition.raw]. }
 pose(fit:=Board.cost _ _ fund _ _ (Workspace.field _ _ _ _ _ 3 orig)bill).
 assert(pair:derives G(HitTyping.pair e(a 0)(a 1)(a 2)t x y(a 4)(a 8))).
 { eapply(CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ q x y (a 3)(a 4)(a 8)(a 9)(a 10)(a 6)
   (Settings.dest_typing _ _ m)(Settings.dest_labels _ _ m)(Board.six_marks _ _ fund)prev
   (cop _ _ (guards 1 _ _ eq_refl))(cop _ _ (guards 2 _ _ eq_refl))(cop _ _ (guards 3 _ _ eq_refl))).
   - eapply transitive;[apply(Install.typing_address _ (e 2))|exact(Board.six_room _ _ fund)].
     repeat apply ManuscriptOperandWeakening.Conversion.cons_fit;first[exact(ManuscriptOperandWeakening.Conversion.nil_fit _ _)|
     exact fit|exact(raw 3)|exact(small 0)|exact(small 1)|exact(small 2)|exact(small 5)|exact(small 6)].
   - eapply transitive;[apply(Install.label_address _ (e 2))|exact(Board.marks_room _ _ fund)].
     repeat apply ManuscriptOperandWeakening.Conversion.cons_fit;first[exact(ManuscriptOperandWeakening.Conversion.nil_fit _ _)|exact fit|exact(raw 4)]. }
 apply(Answer.put _ _ _ _ _ _ _ _ _ _ _ t l r ep).
 apply and_intro;[exact pair|apply and_intro;[exact edge|apply and_intro;[exact bill|]]].
 eapply transitive;[exact(and_right _ _ _ cost)|apply Double.mono,Renewal.weight_mono].
 exact(ArithmeticCallBounds.forget_successor _ _ _(child_code G CConversion[a 3;a 4;a 5;a 6]2 ltac:(cbn;lia))).
Qed.
Print Assumptions write.
