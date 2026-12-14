(** A bounded row for a physical operand: the actual substituted classifier
    and a reading of that classifier, sharing the original script limit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticSourceModelWitnesses
 ArithmeticDevelopedReadbackFixed ArithmeticGuardedSubstitutionSweep ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOperandRow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cert:=ArithmeticDevelopedReadbackFixed.cert. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Definition point W R N T b n B x y d u:=And(raw W R B x y)(cert N T b n y d u).
Lemma point_ren W R N T b n B x y d u f:rename_formula f(point W R N T b n B x y d u)=
 point(rn f W)(rn f R)(rn f N)(rn f T)b(rn f n)(rn f B)(rn f x)(rn f y)(rn f d)(rn f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,ArithmeticDevelopedReadbackFixed.cert_ren;reflexivity. Qed.
Lemma point_sub W R N T b n B x y d u f:subst_formula f(point W R N T b n B x y d u)=
 point(st f W)(st f R)(st f N)(st f T)b(st f n)(st f B)(st f x)(st f y)(st f d)(st f u).
Proof. unfold point,raw;cbn [subst_formula];rewrite fact_subst,ArithmeticDevelopedReadbackFixed.cert_sub;reflexivity. Qed.
Definition row W R N T b n B x d u X:=And(fact R(Succ W) Scope[n;x])
 (BEx X (point (shift_term W)(shift_term R)(shift_term N)(shift_term T)b(shift_term n)(shift_term B)(shift_term x)(Var 0)(shift_term d)(shift_term u))).
Lemma row_ren W R N T b n B x d u X f:rename_formula f(row W R N T b n B x d u X)=
 row(rn f W)(rn f R)(rn f N)(rn f T)b(rn f n)(rn f B)(rn f x)(rn f d)(rn f u)(rn f X).
Proof. unfold row,BEx;cbn [rename_formula rename_term lift_rename];rewrite fact_rename,point_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma row_sub W R N T b n B x d u X f:subst_formula f(row W R N T b n B x d u X)=
 row(st f W)(st f R)(st f N)(st f T)b(st f n)(st f B)(st f x)(st f d)(st f u)(st f X).
Proof. unfold row,BEx;cbn [subst_formula subst_term lift_subst];rewrite fact_subst,point_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma row_bounded W R N T b n B x d u X:bounded(row W R N T b n B x d u X).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_ex,bounded_and;[apply fact_bounded|apply ArithmeticDevelopedReadbackFixed.cert_bounded]]. Qed.
Definition pack G W R N T b n B x y d u X (sc:derives G(fact R(Succ W)Scope[n;x]))(by0:derives G(Le y X))
 (sub:derives G(raw W R B x y))(rd:derives G(cert N T b n y d u)):derives G(row W R N T b n B x d u X).
Proof.
 apply and_intro;[exact sc|];eapply(ex_intro _ _ y);unfold inst;cbn [subst_formula subst_term replace_zero];
 rewrite point_sub,!instantiate_shift_term;apply and_intro;[exact by0|apply and_intro;assumption].
Defined.
Definition open_row G W R N T b n B x d u X Z (s:derives G(row W R N T b n B x d u X))
 (go:forall J f y,mv G J f->derives J(fact(rn f R)(Succ(rn f W))Scope[rn f n;rn f x])->derives J(Le y(rn f X))->
 derives J(raw(rn f W)(rn f R)(rn f B)(rn f x)y)->derives J(cert(rn f N)(rn f T)b(rn f n)y(rn f d)(rn f u))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[eapply and_right;exact s|];match goal with |-derives (?F::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(got:=here K F) end.
 eapply(go _ S (Var 0)m);[pose proof(m _ (and_left _ _ _ s)) as sc;rewrite fact_rename in sc;exact sc|
 eapply and_left;exact got|eapply and_left;eapply and_right;exact got|do 2 eapply and_right;exact got].
Qed.
End ArithmeticDevelopedOperandRow.
Print Assumptions ArithmeticDevelopedOperandRow.open_row.
