(** A normality witness from any observer can be recovered in the actual
    destination using just the bounds of the selected history digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticFusedZeroBinderPrice ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticRawNormalRecovery ArithmeticStructuralCallBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticGradedSourceRemainder
 ArithmeticGradedSourceReadback ArithmeticTypedSourceReadbackReceipts ArithmeticAtomicRankedHistories ArithmeticWorkerBodyAtomicSyntax ArithmeticNormalizedFacts
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses.
Module ArithmeticRankedEndpointObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation run:=ArithmeticParallelPassBounds.runs.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation graded:=ArithmeticGradedSourceRemainder.graded.
Local Abbreviation seed:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Opaque iterate.
Definition recover G N Z v n u (MN:derives G (conditions N)) (MZ:derives G (conditions Z))
 (NF:derives G (normal N n u)) (BN:derives G (Le n v)) (BU:derives G (Le u (Exp(Succ(run v)))))
 (SX:derives G (Le (iterate 386 v) (syntax_bound Z))) (NX:derives G (Le (iterate 386 v) (normal_bound Z))):derives G (normal Z n u).
Proof.
 pose (c:=Add n u);assert (bn:derives G (Le n c)) by apply ArithmeticAdditionCancellation.extend_right.
 assert (bu:derives G (Le u c)) by apply ArithmeticDigitBounds.extend_left.
 assert (B:derives G (Le (seed n u) (iterate 386 v))).
 { rewrite (iterate_add 85 301);apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);
 [eapply transitive;[exact BN|apply increasing]|apply ArithmeticGreedyLocalPrice.endpoint;exact BU]. }
 eapply (ArithmeticRawNormalRecovery.recover _ true _ _ _ _ _ _ _ _ (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [c;c]));
 [exact (normal_model _ _ MN)|exact (original_model _ _ MZ)|exact (normal_model _ _ MZ)| |exact NF| |].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact B|exact NX]].
 - eapply (ArithmeticPolynomialWorkerScope.from_normal _ N c);[exact MN|exact (original_model _ _ MZ)| |exact bn|exact bu|exact NF].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact B|exact SX]].
 - unfold ArithmeticCheckerProgram.invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Qed.
Definition destination G Z v q n t x L r u (MZ:derives G (conditions Z)) (BN:derives G (Le n v))
 (SX:derives G (Le (iterate 386 v) (syntax_bound Z))) (NX:derives G (Le (iterate 386 v) (normal_bound Z))) (H:derives G (next (share v q) n t x L r u))
 (choose:forall A,(forall J f N,ext G J f->derives J (conditions N)->derives J (normal N (rn f n) (rn f u))->derives J (rename_formula f A))->derives G A):derives G (normal Z n u).
Proof.
 pose proof (and_left _ _ _ (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ H)) as bound.
 apply choose;intros J f N m md nf;rewrite normal_rename;eapply recover;[exact md|pose proof (m _ MZ) as z;rewrite conditions_rename in z;exact z|exact nf|exact (m _ BN)| | |].
 - change (derives G (Le u (Exp (Succ (run v))))) in bound;pose proof (m _ bound) as b;cbn [rename_formula rename_term] in b;rewrite ArithmeticParallelPassBounds.runs_rename in b;exact b.
 - pose proof (m _ SX) as b;cbn [rename_formula] in b;rewrite iterate_rename in b;exact b.
 - pose proof (m _ NX) as b;cbn [rename_formula] in b;rewrite iterate_rename in b;exact b.
Qed.
Theorem zero G P Z v q n t x L r u g (MZ:derives G (conditions Z)) (BN:derives G (Le n v))
 (SX:derives G (Le (iterate 386 v) (syntax_bound Z))) (NX:derives G (Le (iterate 386 v) (normal_bound Z))) (E:derives G (Eq r Zero))
 (H:derives G (graded P (share v q) n t x L r u g)):derives G (normal Z n u).
Proof. eapply destination;[exact MZ|exact BN|exact SX|exact NX|eapply ArithmeticGradedSourceReadback.forget;exact H|].
 intros A go;eapply ArithmeticGradedSourceRemainder.terminal;[exact E|exact H|exact go]. Qed.
Theorem atomic G P Z v q n t x L r u (MP:derives G (conditions P)) (MZ:derives G (conditions Z)) (BN:derives G (Le n v))
 (SX:derives G (Le (iterate 386 v) (syntax_bound Z))) (NX:derives G (Le (iterate 386 v) (normal_bound Z))) (F:derives G (ArithmeticParallelPassBounds.ready v q))
 (T:derives G (normal P (Succ n) t)) (X:derives G (ArithmeticWorkerBodyAtomicSyntax.seen false P n x)) (H:derives G (next (share v q) n t x L r u)):derives G (normal Z n u).
Proof. eapply destination;[exact MZ|exact BN|exact SX|exact NX|exact H|];intros A go;eapply ArithmeticAtomicRankedHistories.observe;
 [exact MP|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|exact T|exact X|exact H|exact go]. Qed.
End ArithmeticRankedEndpointObservation.
Print Assumptions ArithmeticRankedEndpointObservation.zero.
Print Assumptions ArithmeticRankedEndpointObservation.atomic.
