(** A one-action occurrence history exposing a lambda at a typed variable
    returns the exact selected replacement and its complete decoration,
    even when arbitrarily many real passes follow that selection. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticOccurrenceRoutes
 ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteInduction
 ArithmeticOccurrenceVariableAction ArithmeticVariableRouteSyntax ArithmeticVariableRouteBounds ArithmeticVariableRouteDescent
 ArithmeticTypedVariableRoute ArithmeticFirstSelectedCallee ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankStampWitness
 ArithmeticSelectedStampWitness ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticSharedApplicationReturn
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicZeroSweepSyntax ArithmeticFusedSymbolicZeroSuffix.
Module ArithmeticFusedSymbolicVariableReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation var := (unary TVar).
Local Abbreviation lam := (binary TLam).
Local Abbreviation code := ArithmeticOccurrenceRoutes.code.
Local Abbreviation box := ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation number := ArithmeticOccurrenceVariableAction.num.
Local Abbreviation paid := ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation same := ArithmeticFusedSymbolicZeroSweepSyntax.same.
Local Abbreviation live := ArithmeticOccurrenceRouteLive.live.
Local Abbreviation seed := ArithmeticVariableRouteBounds.seed.
Local Abbreviation model := ArithmeticRankedRedexCases.model_at.
Local Abbreviation rank := ArithmeticRankedRedexCases.entry.
Local Ltac get H := first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition returned p c k n x e m u a :=
 And (number (box p) c k) (And (Eq m n)(same x e u a)).
Theorem at_lambda G X p q o z H n D c l g h cap plane x e grade flag
 d w k m u a B t
 (share:derives G (ArithmeticSharedApplicationReturn.shared p q o z (ArithmeticRankStampWitness.carrier(obs X)) H))
 (passes:derives G (ArithmeticLiftedPassConstructors.tables(ArithmeticLiftedPassStorage.fields p)))
 (source:derives G (payload X (Succ n) D (var c) g l h))
 (mr:derives G (model cap))(rr:derives G (rank cap Zero plane x e grade flag))
 (cost:derives G (Le d H))(small:derives G (Le(Succ w)(Exp(paid z))))(word:derives G (Eq w(code k x e)))
 (path:derives G (live q z d w (Succ n)(var c) l m u a))(exposed:derives G (Eq u(lam B t))):
 derives G (returned q c k n x e m u a).
Proof.
 pose (P:=ArithmeticTypedVariableRoute.state p q z H (Succ n)c l).
 pose (res:=ArithmeticTypedVariableRoute.initialize G X p q o z H (Succ n) D c l g h share passes source).
 eapply (ArithmeticFirstSelectedCallee.from_path G X p q o z H n D c l g h d w k x e m u a B t);
 [exact share|exact passes|exact source|exact cost|exact path|exact exposed|exact small|exact word|].
 intros J f len mv num lim tail.
 pose proof (mv _ res) as resources;rewrite ArithmeticVariableRouteBounds.seed_ren in resources.
 pose proof (mv _ mr) as mm;unfold model in mm;rewrite ArithmeticRankedRedexProgram.model_rename in mm.
 pose proof (mv _ rr) as orig;unfold rank in orig;rewrite ArithmeticRankedRedexProgram.fact_rename in orig.
 pose (funds:=and_left _ _ _ resources).
 unfold returned,number,same;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename;apply and_intro;[exact num|].
 eapply (ArithmeticFusedSymbolicZeroSuffix.fixed J (ren f P)(ren f cap)(rn f z)(rn f H) len (rn f n)
   (rn f x)(rn f e)(rn f m)(rn f u)(rn f a)(rn f plane)(rn f grade)(rn f flag));
 [get funds|get resources|exact mm|exact orig|eapply transitive;[exact lim|exact (mv _ cost)]|exact tail].
Qed.
End ArithmeticFusedSymbolicVariableReturn.
Print Assumptions ArithmeticFusedSymbolicVariableReturn.at_lambda.
