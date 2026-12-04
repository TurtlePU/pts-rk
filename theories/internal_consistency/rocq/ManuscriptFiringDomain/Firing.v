(** Generation at a firing application. The operator and operand are the
    two actual processed children. No typing inversion or product equality
    is supplied by the caller. *)
From Stdlib Require Import List.
From ManuscriptFiringDomain Require Exposure Operand.
From ManuscriptConvertedOperator Require Path.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From AgreementIntegration Require AgreementProjectedRows AgreementOpeningFrame.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right. Local Abbreviation rn:=rename_term.
Lemma decoded G W R0 a c i k (raw:derives G(model W R0(Succ W)))(eq:derives G(Eq a c))
 (x:derives G(fact R0(Succ W)Natural[a;i]))(y:derives G(fact R0(Succ W)Natural[c;k])):
 derives G(Eq k i).
Proof. eapply ArithmeticNaturalFunctionality.natural_unique;[exact raw|exact y|].
 eapply two_equal;[exact eq|apply eq_reflexivity|exact x]. Qed.
Lemma grade G V H LV LH n D E c s h C i j (eq:derives G(Eq i j))
 (a:derives G(CertificateLabels.paired LV LH V H n D E c s h C i)):
 derives G(CertificateLabels.paired LV LH V H n D E c s h C j).
Proof. apply and_intro;[|exact(R _ _ _ a)]. eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;s;C;i]);[|exact(L _ _ _ a)].
 repeat split;first[apply eq_reflexivity|exact eq|exact tt]. Qed.
Theorem children G e p q b U H K op arg ac dc C D ic jc s h Z
 (M:derives G(Path.resources e))(w:Operand.bank G e p b U H K)(opening:AgreementOpeningFrame.opening G p q)
 (include_signed:derives G(Le(e 15)(p 0)))
 (operator:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)op
 (HeadGrade.subject e)(HeadGrade.label e)(prod ac dc C D)(e 9)))
 (operand:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)arg s h C ic))
 (dom:derives G(fact(e 3)(Succ(e 2))Natural[ac;ic]))(cod:derives G(fact(e 3)(Succ(e 2))Natural[dc;jc]))
 (use:forall J f,moves G J f->forall B i j k,
 derives J(Body.stored(acted f e)(rn f op)B i j k)->
 derives J(Exposure.agreement(acted f p)(acted f q)(rn f(e 6))(rn f(e 12))(rn f(e 13))
 (rn f ac)(rn f dc)(rn f(e 10))B(rn f C)(rn f D))->
 derives J(Eq(rn f ic)i)->derives J(Eq(rn f jc)j)->
 derives J(Operand.held(rn f U)(rn f H)(rn f K)(rn f(e 6))(rn f(e 7))(rn f(e 8))(rn f s)(rn f h)(rn f(e 10))i)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Exposure.from_pair G e p q op ac dc C D Z M(Operand.projection w)opening(Operand.include_raw w)include_signed operator).
 intros J f mv B i j k body agreement.
 pose(w':=Operand.move _ _ _ _ _ _ _ _ _ mv w). pose(nums:=L _ _ _(R _ _ _ body)).
 pose proof(mv _ dom)as dn;pose proof(mv _ cod)as cn;rewrite fact_rename in dn,cn.
 pose(di:=decoded _ _ _ _ _ _ _ (Operand.old_raw w')(L _ _ _ agreement)(L _ _ _ nums)dn).
 pose(dj:=decoded _ _ _ _ _ _ _ (Operand.old_raw w')(L _ _ _(R _ _ _ agreement))(L _ _ _(R _ _ _ nums))cn).
 pose proof(mv _ operand)as u;rewrite TypedCap.paired_ren in u.
 pose(at_grade:=grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ di u).
 apply(use _ _ mv _ _ _ _ body agreement di dj).
 exact(Operand.at_domain _ (acted f e)(acted f p)(acted f q)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w' at_grade agreement).
Qed.
Print Assumptions children.
