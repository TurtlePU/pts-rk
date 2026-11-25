(** Read a selected callee directly from the original typed variable. In a
    single-action history the replacement is the literal first argument,
    with its original stamp, and the remaining path starts at that pair. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFactTransport ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedCompactRows ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticApplicationOccurrenceRoutes ArithmeticFirstApplicationReturn ArithmeticSharedApplicationReturn ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticRetainedRouteSyntax ArithmeticTypedRetainedRoute ArithmeticVariableRouteSyntax ArithmeticVariableRouteBounds ArithmeticVariableRouteDescent ArithmeticRouteFirstSelection ArithmeticSourceModelWitnesses ArithmeticOccurrenceWordSuffix ArithmeticRetainedRouteOperations ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCallSyntax.
Module ArithmeticTypedVariableRoute.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticFactTransport ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation seed:=ArithmeticVariableRouteBounds.seed.
Local Abbreviation picked:=ArithmeticVariableRouteSyntax.selected.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition state (p q:fs) z H n c l i:=match i with 8=>box p 2|9=>box p 3|10=>box p 4|11=>box p 5|12=>z|13=>H|14=>n|15=>var c|16=>l|17=>c|_=>q i end.
Definition initialize G X p q o z H n D c l g h (S:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (tables(box p)))(O:derives G (payload X n D (var c) g l h)):derives G (seed (state p q z H n c l)).
Proof.
 pose proof (ArithmeticApplicationOccurrenceRoutes.fields _ X z n D _ g _ h ltac:(get S) O) as bounds;pose proof (and_left _ _ _ S) as funds;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ S))) as inc.
 apply and_intro;[exact funds|apply and_intro;[eapply ArithmeticTypedRetainedRoute.replace_model;[apply symmetry;get S|apply symmetry;get S|exact P]|apply and_intro;[eapply and_left;eapply and_right;exact inc|apply and_intro;[apply eq_reflexivity|apply and_intro;[|get bounds]]]]].
 eapply (ArithmeticOccurrenceRouteBudget.local G q z H);[get funds|apply ArithmeticOccurrenceRouteBudget.small;eapply (transitive G _ (var c));[apply ArithmeticRankedCompactRows.right_small|get bounds]].
Defined.
Theorem at_lambda G X p q o z H n D c l g h d w m u a A t (S:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (tables(box p)))(O:derives G (payload X n D (var c)g l h))(F:derives G (Le d H))(R:derives G (live q z d w n (var c)l m u a))(E:derives G (Eq u(lam A t))):derives G (ArithmeticVariableRouteSyntax.branch true (state p q z H n c l)d w m u a).
Proof. eapply (ArithmeticVariableRouteDescent.generated _ _ _ _ _ _ _ A t);[exact (initialize _ _ _ _ _ _ _ _ _ _ _ _ _ S P O)|exact F|do 3 eapply and_right;exact R|exact E]. Qed.
Definition change_source G q z d w n u a n' u' a' m v b (N:derives G (Eq n n'))(U:derives G (Eq u u'))(A:derives G (Eq a a'))(R:derives G (live q z d w n u a m v b)):derives G (live q z d w n' u' a' m v b).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ R)) as bounds;apply and_intro;[get R|apply and_intro;[apply and_intro;[eapply left_equality;[exact N|get bounds]|apply and_intro;eapply left_equality;[exact U|get bounds|exact A|get bounds]]|apply and_intro;[get R|]]].
 eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact R];repeat first [split|exact tt|apply eq_reflexivity|exact N|exact U|exact A].
Defined.
Definition from_event G p d w m u a s n k x e (M:derives G (seed p))(O:derives G (picked p d w m u a s))(B:derives G (Le(Succ w)(Exp(width(p 12)))))(W:derives G (Eq w(code k x e)))(N:derives G (Eq(p 14)(Succ n))):
 derives G (And (ArithmeticRouteFirstSelection.exact_action p s k x e)(live p (p 12)(s 7) Zero n x e m u a)).
Proof.
 pose proof (ArithmeticRouteFirstSelection.identify _ _ _ _ _ _ _ _ _ _ _ M O B W) as hit;apply and_intro;[exact hit|].
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as tail.
 assert (eqn:derives G (Eq(s 2)n)) by (eapply imp_elim;[apply arithmetic,successor_injective|eapply transitivity;[get hit|exact N]]).
 pose proof (change_source G p (p 12)(s 7)(s 8)(s 2)(s 5)(s 6)n x e m u a eqn ltac:(get hit) ltac:(get hit) tail) as path.
 assert (word:derives G (Eq(s 8) Zero)) by get hit.
 apply and_intro;[eapply left_equality;[exact (successor _ _ _ word)|get path]|apply and_intro;[get path|apply and_intro;[get path|]]].
 eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact path];repeat first [split|exact tt|apply eq_reflexivity|exact word].
Qed.
End ArithmeticTypedVariableRoute.
Print Assumptions ArithmeticTypedVariableRoute.at_lambda.
Print Assumptions ArithmeticTypedVariableRoute.from_event.
