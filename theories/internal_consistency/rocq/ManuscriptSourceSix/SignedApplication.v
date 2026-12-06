(** Both signed children are read in one source table. The two fixed-side
    grafts meet at exactly [g u] and the receiver stores one ETrans. *)
From ManuscriptSourceSix Require Export SignedSteps.
From AgreementIntegration Require AgreementApplication AgreementApplicationResult AgreementApplicationBudget.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:= (binary TApp).
Definition frame V K R m n:=SignedRows.regs[Zero;Zero;Zero;V;K;R;m;n].
Definition base S u:=Workspace.price(Add S u).
Definition cap S u:=AgreementApplicationBudget.capacity(base S u) S.
Definition sizes S n f g u v:=[n;ap f u;ap g u;ap g v;cap S u;cap S g].
Definition limit S n f g u v:=codes(sizes S n f g u v).
Lemma forget G e S b p x y B
 (old:derives G(AgreementApplicationResult.result b(e 3)(e 4)(e 7)p x y))
 (input:derives G(Le p S))(limit:derives G(Le(AgreementApplicationBudget.capacity b S)B)):
 derives G(answer e B x y).
Proof.
 eapply AgreementApplicationResult.take;[exact old|]. intros J f w mv cost row.
 rewrite answer_ren. eapply SignedFamily.write;[exact row|].
 pose proof(mv _ limit)as L;cbn[rename_formula]in L;rewrite AgreementApplicationResult.cap_ren in L.
 eapply transitive;[|exact L]. apply AgreementApplicationBudget.bound.
 eapply AgreementApplicationBudget.widen;[exact(mv _ input)|exact cost].
Qed.
Theorem binary_application G S H W R V K n p q f g u v
 (source:derives G(TypingProgram.model S R(Succ W)H))
 (target:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(grow:derives G(Le S V))
 (first_scope:derives G(fact R(Succ W)Scope[n;u]))(second_scope:derives G(fact R(Succ W)Scope[n;g]))
 (first_raw:derives G(Le(base S u)W))(second_raw:derives G(Le(base S g)W))
 (first_room:derives G(Le(AgreementApplicationBudget.receiver(cap S u))V))
 (second_room:derives G(Le(AgreementApplicationBudget.receiver(cap S g))V))
 (join_room:derives G(Le(Workspace.price(limit S n f g u v))V))
 (operator:derives G(SignedRows.row S H n p f g))(operand:derives G(SignedRows.row S H n q u v)):
 derives G(answer(frame V K R(Succ W)n)(Workspace.price(limit S n f g u v))(ap f u)(ap g v)).
Proof.
 pose(e:=frame V K R(Succ W)n). pose(B:=limit S n f g u v).
 pose(bound:=SignedRows.fits G(sizes S n f g u v)).
 pose(l:=AgreementApplication.congruence G false S H R W V K u n p f g source target raw grow first_raw first_room operator first_scope).
 pose(r:=AgreementApplication.congruence G true S H R W V K g n q u v source target raw grow second_raw second_room operand second_scope).
 apply(SignedSteps.join_at G e B (ap f u)(ap g u)(ap g v)).
 - exact((target,join_room),bound 0).
 - exact(bound 1).
 - exact(bound 2).
 - exact(bound 3).
 - eapply (forget _ e S (base S u) p);[exact l| |exact(bound 4)].
   exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 operator)).
 - eapply (forget _ e S (base S g) q);[exact r| |exact(bound 5)].
   exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 operand)).
Qed.
Print Assumptions binary_application.
