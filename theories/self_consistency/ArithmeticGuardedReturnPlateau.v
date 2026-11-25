(** The grade of the returned classifier never increases over adjacent
    genuine calls, including when an abstracted body returns another
    abstraction. Equality of consecutive codomain grades forces the later
    body already to have been a lambda if it too returns a function. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironment ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticCapturedLowerEntry ArithmeticGuardedCapturedRank ArithmeticGuardedReturnedGrade
 ArithmeticFactTransport ArithmeticSuccessorDeductions ArithmeticGuardedOperandCases ArithmeticSourceModelWitnesses ArithmeticTypedProductGrades ArithmeticBinaryConstructors.
Module ArithmeticGuardedReturnPlateau.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation nl:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Section Consecutive.
Variables (G:list formula)(P Q S:parameters)(s t:nat->term)(b x h y j c X H Y K:term).
Variables (MS:derives G (conditions S))(I:derives G (inc P S))(J:derives G (inc Q S))(R:derives G (row P s b x h y j))(R1:derives G (row Q t c X H Y K))
 (depth:derives G (Eq (s 0)(t 0)))(ctx:derives G (Eq (s 1)(t 1)))(cls:derives G (Eq (s 6)(pi(t 3)(t 4)))).
Theorem next:derives G (ArithmeticTypedProductGrades.bounds (t 8)(t 10)(s 10)).
Proof.
 assert (type:derives G (ArithmeticTypedEnvironmentSyntax.typing P (s 0)(s 1)(s 6)(srt(s 9)))) by near R.
 eapply (ArithmeticGuardedCapturedRank.bounds _ _ _ _ _ _ _ _ _ _ MS J R1).
 eapply (ArithmeticTypedEnvironment.class_intro G S (s 10)(t 0)(t 1)(pi(t 3)(t 4))(s 9)(s 10)).
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get R.
 - apply reflexive.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I type)];fields.
Qed.
Theorem strict A v (MQ:derives G (conditions Q))(N:derives G (Not(nl c)))(F:derives G (Eq(t 5)(lam A v))):
 derives G (Le (Succ(t 10))(s 10)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticGuardedReturnedGrade.limits _ _ _ _ _ _ _ _ _ _ MQ R1 N F)|exact (and_left _ _ _ next)]. Qed.
Theorem plateau A v Z (MQ:derives G (conditions Q))(F:derives G (Eq(t 5)(lam A v)))(same:derives G (Le (s 10)(t 10)))
 (keep:forall J f ann body,mv G J f->derives J (Eq(rn f c)(lam ann body))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticGuardedOperandCases.choose;[exact MQ|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R1))))| |exact keep].
 intros J0 f m N;apply false_elim.
 pose proof (m _ MQ) as mm;rewrite conditions_rename in mm;pose proof (m _ R1) as rr;rewrite ArithmeticCapturedLowerEntry.row_ren in rr.
 pose proof (m _ F) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (ArithmeticGuardedReturnedGrade.limits _ _ _ _ _ _ _ _ _ _ mm rr N eq) as lower.
 eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible J0 (rn f(t 8)))|].
 eapply transitive;[exact (m _ (and_left _ _ _ next))|eapply transitive;[exact (m _ same)|exact lower]].
Qed.
End Consecutive.
End ArithmeticGuardedReturnPlateau.
Print Assumptions ArithmeticGuardedReturnPlateau.next.
Print Assumptions ArithmeticGuardedReturnPlateau.plateau.
