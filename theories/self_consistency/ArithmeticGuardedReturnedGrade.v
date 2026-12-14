(** Follow the actual returned classifier from a nonlambda body into the
    next generated application. Both finite rows may use different models.
    Their common observer compares the real product and its two sort grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironment ArithmeticTypedSourceTransfer ArithmeticTypedProductGrades ArithmeticTypedRankDescent ArithmeticCapturedSpineGrades ArithmeticCapturedLowerEntry
 ArithmeticGuardedCapturedRank ArithmeticGuardedCapturedArgument ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticNeutralSpineGrade ArithmeticTermTowerBounds
 ArithmeticGuardedArgumentSelection ArithmeticDiscreteOrder ArithmeticEquality.
Module ArithmeticGuardedReturnedGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation price:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation dst:=ArithmeticGuardedArgumentSelection.funded.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition limits G P s b x h y j A t (M:derives G (conditions P))(R:derives G (row P s b x h y j))
 (F:derives G (Not(lambda b)))(E:derives G (Eq (s 5)(lam A t))):derives G (Le (s 10)(s 8)).
Proof.
 exact (ArithmeticCapturedSpineGrades.returned G P (s 0)(s 1)(s 3)(s 2)(s 7)(s 8) b (s 4) x h (s 5) A t (s 9)(s 10) M
 ltac:(near R) ltac:(near R) ltac:(get R) ltac:(near R) ltac:(near R) F ltac:(near R) ltac:(near R) E ltac:(near R) ltac:(get R)).
Qed.
Definition product G P Q s b x h y j A t n D dom cod (M:derives G (conditions P))(I:derives G (inc P Q))(R:derives G (row P s b x h y j))
 (F:derives G (Not(lambda b)))(E:derives G (Eq (s 5)(lam A t)))
 (N:derives G (Eq (s 0) n))(D0:derives G (Eq (s 1) D))(T:derives G (Eq (s 6)(pi dom cod))):
 derives G (price Q (s 8) n D (pi dom cod)).
Proof.
 pose proof (limits _ _ _ _ _ _ _ _ _ _ M R F E) as bound.
 assert (norm:derives G (ArithmeticHereditaryNormalSyntax.normal P (s 0)(s 6))) by near R.
 assert (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing P (s 0)(s 1)(s 6)(srt(s 9)))) by near R.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I norm)];fields.
 - eapply (ArithmeticTypedEnvironment.class_intro G Q (s 8) n D (pi dom cod)(s 9)(s 10));[eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get R|exact bound|].
   eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I typed)];fields.
Qed.
Section Adjacent.
Variables (G:list formula)(P Q S:parameters)(s s1:nat->term)(b x h y j A t b1 x1 h1 y1 j1:term).
Variables (M:derives G (conditions P))(MS:derives G (conditions S))(I:derives G (inc P S))(J:derives G (inc Q S))
 (R:derives G (row P s b x h y j))(R1:derives G (row Q s1 b1 x1 h1 y1 j1))
 (F:derives G (Not(lambda b)))(E:derives G (Eq (s 5)(lam A t)))
 (depth:derives G (Eq (s 0)(s1 0)))(ctx:derives G (Eq (s 1)(s1 1)))(classifier:derives G (Eq (s 6)(pi (s1 3)(s1 4)))).
Theorem next:derives G (ArithmeticTypedProductGrades.bounds (s1 8)(s1 10)(s 8)).
Proof. pose proof (product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M I R F E depth ctx classifier) as pr.
 exact (ArithmeticGuardedCapturedRank.bounds _ _ _ _ _ _ _ _ _ _ MS J R1 (and_right _ _ _ pr)). Qed.
Theorem at_one N v (Q0:derives G (conditions Q))(N0:derives G (conditions N))(iq:derives G (inc Q N))
 (sx:derives G (Le (syntax_bound Q)(it 3669 v)))(nx:derives G (Le (normal_bound Q)(it 3669 v)))
 (fund:derives G (dst N (it (4781+3669) v)))(small:derives G (Le (s 8)(Succ Zero))):
 derives G (goal N (s1 0)(s1 1)(s1 5)(s1 6)(s1 9)).
Proof. eapply (ArithmeticGuardedCapturedArgument.at_funded G Q N s1 b1 x1 h1 y1 j1 v Q0 N0 iq sx nx fund);[|exact R1].
 apply imp_intro,under,ArithmeticDiscreteOrder.reflects;eapply transitive;[exact (and_left _ _ _ next)|exact small]. Qed.
End Adjacent.
End ArithmeticGuardedReturnedGrade.
Print Assumptions ArithmeticGuardedReturnedGrade.next.
Print Assumptions ArithmeticGuardedReturnedGrade.at_one.
