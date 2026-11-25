(** Fund both children of a normal application at the original beta rule's
    final sweep digit. Their raw substitutions and pass counts are fixed by
    that rule. The argument and function may use their own observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBinderTrip ArithmeticSourceModelWitnesses ArithmeticTypedSourceImages
 ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelResiduals ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps
 ArithmeticSelectedSourceHistories ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticFactTransport
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticNeutralApplicationResiduals ArithmeticTypedEnvironmentSyntax ArithmeticReadbackParallelDigits.
Module ArithmeticSourceBetaApplicationParts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app:=(binary TApp).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation pair:=ArithmeticTypedSourceParallelResiduals.certificate.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Definition children G P n t f a (M:derives G (conditions P)) (N:derives G (norm P n t)) (E:derives G (Eq t (app f a))):
 derives G (And (norm P n f)(norm P n a)).
Proof.
 pose proof (normal_model _ _ M) as m.
 assert (nf:derives G (norm P n (app f a))) by
 (eapply ArithmeticFactTransport.transport;[|exact N];repeat first [split|exact tt|apply eq_reflexivity|exact E]).
 pose proof (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ n f a m
 (ArithmeticNormalAtomicView.normal_atomic _ TApp _ _ _ _ _ _ _ ltac:(discriminate) m nf)) as bs.
 apply and_intro;[eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact m|eapply and_left;exact bs]|eapply and_right;exact bs].
Qed.
Definition choose G e a b c r d i k w p wa wc wt wx v q j h u z t f s
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (N:derives G (norm (at_model w)(Succ(p 2)) t)) (E:derives G (Eq t (app f s))):
 derives G (pair v (p 2)(wa 7) f s (wx 7)(p 12)).
Proof.
 destruct O as [[tr origin bg rr da dc dt dx] gr D F H K].
 pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid;pose (P:=at_model w).
 assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (children _ _ _ _ _ _ M N E) as fc.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 384 ltac:(lia) e a b c r d i k w p tr origin bg) as win.
 eapply (ArithmeticTypedSourceLocalSweeps.at_row G e w b);[exact (ArithmeticSourceBinderTrip.segment tr)|exact paid|exact win|exact D|].
 apply and_intro;[eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact da|].
 apply and_intro;[eapply and_left;exact fc|apply and_intro;[eapply and_right;exact fc|eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dx]].
Qed.
Definition with_children G e a b c r d i k w p wa wc wt wx v q j h u z t f s X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z) (N:derives G (norm (at_model w)(Succ(p 2)) t)) (E:derives G (Eq t (app f s)))
 (use:forall J g q0 F S0 I K,ext G J g->derives J (ready (rn g v) q0)->
 derives J (seen (rn g v) q0 (rn g (p 2))(rn g (wa 7))(rn g f)(rn g (wx 7))(rn g (p 12)) F I)->
 derives J (seen (rn g v) q0 (rn g (p 2))(rn g (wa 7))(rn g s)(rn g (wx 7))(rn g (p 12)) S0 K)->derives J (rename_formula g X)):derives G X.
Proof. eapply ArithmeticSelectedSourceHistories.observers;[exact (choose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t f s O N E)|exact use]. Qed.
Theorem neutral G v p q n A t f s x r u F a j h l
 (P:derives G (ready v p)) (Q:derives G (ready v q)) (E:derives G (Eq t (app f s)))
 (H:derives G (seen v p n A t x r u j)) (K:derives G (seen v q n A f x r F h)) (L:derives G (seen v q n A s x r a l))
 (N:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda F))):derives G (Eq u (app F a)).
Proof.
 pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ Q) as mm.
 eapply (ArithmeticNeutralApplicationResiduals.compare G (share v p)(share v q)(share v q) n t f s x r u F a j h l);
 [apply ArithmeticTypedSourceParallelContractum.shared_model;exact P|exact mm|exact mm|exact E|eapply and_right;exact H|eapply and_right;exact K|eapply and_right;exact L|exact N].
Qed.
End ArithmeticSourceBetaApplicationParts.
Print Assumptions ArithmeticSourceBetaApplicationParts.with_children.
Print Assumptions ArithmeticSourceBetaApplicationParts.neutral.
