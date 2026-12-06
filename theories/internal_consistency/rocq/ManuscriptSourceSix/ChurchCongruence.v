(** Congruence in the two payload fields of the literal Church product.
    All three receiving widths can be fixed before either proof is opened. *)
From ManuscriptSourceSix Require Export Receiver.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From AgreementIntegration Require AgreementApplication AgreementApplicationBudget AgreementApplicationResult.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation frame:=SignedApplication.frame.
Local Abbreviation dummy:=TypingProgram.dummy. Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Definition prefix a b:=ap(ap(ap(TypingProgram.var(nc 0))(TypingProgram.sort(nc 0)))(TypingProgram.sort a))(TypingProgram.sort b).
Definition shell S u:=AgreementApplicationBudget.receiver(SignedApplication.cap S u).
Lemma base_ren S u f:rn f(SignedApplication.base S u)=SignedApplication.base(rn f S)(rn f u).
Proof. unfold SignedApplication.base;rewrite price_ren;reflexivity. Qed.
Lemma cap_ren S u f:rn f(SignedApplication.cap S u)=SignedApplication.cap(rn f S)(rn f u).
Proof. unfold SignedApplication.cap;rewrite AgreementApplicationResult.cap_ren,base_ren;reflexivity. Qed.
Lemma shell_ren S u f:rn f(shell S u)=shell(rn f S)(rn f u).
Proof. unfold shell,AgreementApplicationBudget.receiver;rewrite !price_ren,cap_ren;reflexivity. Qed.
Lemma includes G S u V (space:derives G(Le(shell S u)V)):derives G(Le S V).
Proof. unfold shell,AgreementApplicationBudget.receiver in space;eapply transitive;[|exact space].
 do 4 (eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 256)]).
 apply AgreementApplicationBudget.bound,AgreementApplicationBudget.input_fund.
Qed.
Lemma copy G S H R m V K n cap x y
 (M:derives G(TypingProgram.model S R m H))(N:derives G(TypingProgram.model V R m K))(grow:derives G(Le S V))
 (P:derives G(answer(frame S H R m n)cap x y)):
 derives G(answer(frame V K R m n)cap x y).
Proof.
 assert(inc:derives G(ArithmeticPositiveMonotonicity.included H K(Succ S))).
 { eapply(ArithmeticRelativeModelCarrier.included_models G TypingProgram.program);[exact grow|apply reflexive|
 unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact M|exact N]. }
 eapply open_answer;[exact P|]. intros J f mv q bound old;rewrite answer_ren.
 eapply SignedFamily.write;[|exact bound].
 assert(inc1:derives J(ArithmeticPositiveMonotonicity.included(rn f H)(rn f K)(Succ(rn f S)))).
 {
   pose proof(mv _ inc)as D;rewrite <-ArithmeticDomainSyntax.variables_substitution,AgreementApplicationResult.incl_sub in D;
   rewrite !ArithmeticSubstitutionComposition.term_variables in D;exact D. }
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ old)|apply ArithmeticSuccessorDeductions.successor_monotone;exact(mv _ grow)]|
 eapply ArithmeticPositiveMonotonicity.use_included;[exact inc1|exact(and_left _ _ _ old)|exact(and_right _ _ _ old)]].
Qed.
Section Lift.
Variables (G:list formula)(S H R W V K n side cap x y:term).
Hypothesis src:derives G(TypingProgram.model S R(Succ W)H).
Hypothesis dst:derives G(TypingProgram.model V R(Succ W)K).
Hypothesis raw:derives G(model W R(Succ W)).
Hypothesis sc:derives G(fact R(Succ W)Scope[n;side]).
Hypothesis reserve:derives G(Le(SignedApplication.base S side)W).
Hypothesis space:derives G(Le(shell S side)V).
Local Ltac environment mv:=
 pose proof(mv _ src)as M;pose proof(mv _ dst)as T;rewrite TypingViews.model_ren in M,T;
 pose proof(mv _ raw)as O;rewrite model_rename in O;pose proof(mv _ sc)as U;rewrite fact_rename in U;
 pose proof(mv _ reserve)as B;pose proof(mv _ space)as L;cbn[rename_formula]in B,L;rewrite base_ren in B;rewrite shell_ren in L.
Lemma operand (child:derives G(answer(frame S H R(Succ W)n)cap x y)):
 derives G(answer(frame V K R(Succ W)n)(SignedApplication.cap S side)(ap side x)(ap side y)).
Proof.
 eapply open_answer;[exact child|]. intros J f mv q bound old;rewrite answer_ren,cap_ren,!ArithmeticBinaryConstructors.binary_rename.
 environment mv.
 pose(P:=AgreementApplication.congruence _ true _ _ _ _ _ _ (rn f side)(rn f n)q(rn f x)(rn f y) M T O (includes _ _ _ _ L) B L old U).
 eapply (SignedApplication.forget _ _ (rn f S));[exact P|exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 old))|apply reflexive].
Qed.
Lemma abstract (child:derives G(answer(frame S H R(Succ W)(Succ n))cap x y)):
 derives G(answer(frame V K R(Succ W)n)(SignedApplication.cap S side)(lam side x)(lam side y)).
Proof.
 eapply open_answer;[exact child|]. intros J f mv q bound old;rewrite answer_ren,cap_ren,!ArithmeticBinaryConstructors.binary_rename.
 environment mv.
 pose(P:=BinderSigned.lambda_body _ _ _ _ _ _ _ (rn f side)(rn f n)q(rn f x)(rn f y) M T O (includes _ _ _ _ L) B L old U).
 eapply (SignedApplication.forget _ _ (rn f S));[exact P|exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 old))|apply reflexive].
Qed.
End Lift.
Theorem product_fields G S H V K L Q T D W R n a b x y u v cx cu
 (pr:=prefix a b)
 (m0:derives G(TypingProgram.model S R(Succ W)H))(m1:derives G(TypingProgram.model V R(Succ W)K))
 (m2:derives G(TypingProgram.model L R(Succ W)Q))(m3:derives G(TypingProgram.model T R(Succ W)D))
 (raw:derives G(model W R(Succ W)))
 (prefix_scope:derives G(fact R(Succ W)Scope[Succ n;pr]))(first_operand:derives G(fact R(Succ W)Scope[Succ n;u]))
 (second_operator:derives G(fact R(Succ W)Scope[Succ n;ap pr y]))(annotation:derives G(fact R(Succ W)Scope[n;dummy]))
 (r0:derives G(Le(SignedApplication.base S pr)W))(v0:derives G(Le(shell S pr)V))
 (r1:derives G(Le(Receiver.raw_width V)W))(v1:derives G(Le(Receiver.width V)L))
 (r2:derives G(Le(SignedApplication.base L dummy)W))(v2:derives G(Le(shell L dummy)T))
 (domain:derives G(answer(frame S H R(Succ W)(Succ n))cx x y))(family:derives G(answer(frame S H R(Succ W)(Succ n))cu u v)):
 derives G(answer(frame T D R(Succ W)n)(SignedApplication.cap L dummy)(TypingProgram.pi_code a b x u)(TypingProgram.pi_code a b y v)).
Proof.
 pose(op:=operand _ _ _ _ _ _ _ _ _ _ _ _ m0 m1 raw prefix_scope r0 v0 domain).
 pose(arg:=copy _ _ _ _ _ _ _ _ _ _ _ m0 m1 (includes _ _ _ _ v0) family).
 pose(body:=Receiver.application_answers _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 m2 raw first_operand second_operator r1 v1 op arg).
 exact(abstract _ _ _ _ _ _ _ _ _ _ _ _ m2 m3 raw annotation r2 v2 body).
Qed.
Print Assumptions product_fields.
