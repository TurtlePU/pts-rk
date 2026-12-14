(** Open precisely the outer conversion of the paired operator. The two
    erasures and the signed row come from that very certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticCallBounds ArithmeticFactTransport.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptArithmeticElaboration Require ConversionInput.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptHitGeneration Require Principal.
From ManuscriptPricedGeneration Require State.
From ManuscriptPricedOneConversion Require Lambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Definition key a A0 fn ep:=ConversionInput.code A0(State.full a)fn ep.
Definition shape a A0 fn ep:=Eq(a 10)(key a A0 fn ep).
Lemma key_ren a A0 fn ep f:rn f(key a A0 fn ep)=key(act f a)(rn f A0)(rn f fn)(rn f ep).
Proof. unfold key,ConversionInput.code;rewrite LabelViews.code_ren;cbn [map];unfold State.full;rewrite ManuscriptPrincipalLambda.Body.prod_ren;reflexivity. Qed.
Lemma shape_ren a A0 fn ep f:rename_formula f(shape a A0 fn ep)=shape(act f a)(rn f A0)(rn f fn)(rn f ep).
Proof. unfold shape;cbn [rename_formula];rewrite key_ren;reflexivity. Qed.
Lemma component G a A0 fn ep i (s:derives G(shape a A0 fn ep))(fit:i<4):
 derives G(Le(nth i[A0;State.full a;fn;ep]Zero)(a 10)).
Proof. eapply right_equality;[apply symmetry;exact s|apply ArithmeticCallBounds.forget_successor,GradeInduction.child_code;cbn;lia]. Qed.
Lemma view G V W R H n D E p t A B g ep Z (six:derives G(TypingProgram.model V R(Succ W)H))
 (par:derives G(typed V H n D E(ConversionInput.code A B p ep)t B g))
 (use:forall J f,moves G J f->forall x y,
 derives J(ConversionInput.entries(rn f V)(rn f H)(rn f n)(rn f D)(rn f E)(rn f p)(rn f t)(rn f A)(rn f B)(rn f g)(rn f ep)x y)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(input:=ConversionInput.necessary _ _ _ _ _ _ _ _ _ _ _ _ _ _ six par).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact input].
 match goal with |-derives (?X::?J) _=>exact(use _ _ (ArithmeticSourceModelWitnesses.under_block 2 G V X)(Var 1)(Var 0)(here J X))end.
Qed.
Theorem open_key G e a h A0 fn ep Z (input:State.request G e a h)(s:derives G(shape a A0 fn ep))
 (use:forall J f,moves G J f->forall x y,
 derives J(Lambda.pair(act f e)(rn f fn)(rn f A0))->
 derives J(erases(rn f(e 0))(rn f(e 1))(rn f(e 6))(rn f A0)x)->
 derives J(erases(rn f(e 0))(rn f(e 1))(rn f(e 6))(State.full(act f a))y)->
 derives J(Sites.signed(rn f(e 0))(rn f(e 1))(rn f(e 6))(rn f ep)x y)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(src:=State.old _ _ _ _ input);pose(pair:=State.operator input).
 assert(par:derives G(typed(e 0)(e 1)(e 6)(e 7)(e 8)(key a A0 fn ep)(HeadGrade.subject e)(State.full a)(e 9))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pair)];repeat split;first[exact s|apply eq_reflexivity|exact tt]. }
 pose(lbl:=two_equal _ _ _ _ _ _ _ _ s(eq_reflexivity _ _)(and_right _ _ _ pair)).
 pose(child:=LabelViews.conversion _ _ _ _ _ _ _ _ (ManuscriptReachSetup.Models.labels src)lbl).
 eapply(view _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ManuscriptReachSetup.Models.six src)par).
 intros J f m x y data;unfold ConversionInput.entries in data;rewrite Lambda.subject_ren in data.
 unfold State.full in data;rewrite ManuscriptPrincipalLambda.Body.prod_ren in data.
 pose proof(m _ child)as lab;unfold CertificateLabels.row in lab;rewrite fact_rename in lab;cbn [map]in lab;rewrite HeadGrade.label_ren in lab.
 pose(rest:=and_right _ _ _ data);pose(last:=and_right _ _ _ rest).
 exact(use _ _ m x y(and_intro _ _ _ (and_left _ _ _ data)lab)(and_left _ _ _ rest)(and_left _ _ _ last)(and_right _ _ _ last)).
Qed.
Print Assumptions open_key.
