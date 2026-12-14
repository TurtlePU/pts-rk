(** An independently accepted normal endpoint can be observed again in a
    small model chosen from its depth and code. Its original model carrier
    therefore drops out of the price of readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRawNormalRecovery
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedModelSyntax
 ArithmeticSourceModelWitnesses ArithmeticGreedyResidualEndpoint ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticLambdaWorkerProfile
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDigitSubstitution.
Module ArithmeticGreedyBoundedEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation small:=ArithmeticFusedDomainQuotation.small.
Local Abbreviation scope_cap:=ArithmeticPolynomialWorkerScope.capacity.
Local Abbreviation model:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation result:=ArithmeticGreedyResidualEndpoint.result.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition seed n u:=Add (scope_cap (Add n u)) (small (Add n u)).
Definition price P q n u r:=ArithmeticGreedyResidualEndpoint.price P q (model (seed n u) Zero Zero Zero Zero) n r.
Lemma seed_ren n u f:rename_term f (seed n u)=seed (rename_term f n) (rename_term f u).
Proof. unfold seed;cbn [rename_term];rewrite ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.small_rename;reflexivity. Qed.
Lemma price_ren P q n u r f:rename_term f (price P q n u r)=price (rename_parameters f P) (ren f q) (rename_term f n) (rename_term f u) (rename_term f r).
Proof. unfold price;rewrite ArithmeticGreedyResidualEndpoint.price_ren,ArithmeticTypedModelSyntax.instance_rename,seed_ren;reflexivity. Qed.
Definition recover G N n u A F H S (MN:derives G (conditions N)) (NF:derives G (normal N n u))
 (M:derives G (conditions (model (seed n u) A F H S))):derives G (normal (model (seed n u) A F H S) n u).
Proof.
 pose (P:=model (seed n u) A F H S);pose (D:=Add n u).
 assert (BN:derives G (Le n D)) by apply ArithmeticAdditionCancellation.extend_right.
 assert (BU:derives G (Le u D)) by apply ArithmeticDigitBounds.extend_left.
 eapply (ArithmeticRawNormalRecovery.recover G true (normal_bound N) (syntax_table N) (Succ(syntax_bound N)) (normal_table N)
 (syntax_bound P) A (normal_bound P) F (invoke Scope [D;D]));[exact (normal_model _ _ MN)|exact (original_model _ _ M)|exact (normal_model _ _ M)| |exact NF| |].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticTypedModelSyntax.normal_cover].
 - eapply (ArithmeticPolynomialWorkerScope.from_normal G N D);[exact MN|exact (original_model _ _ M)| |exact BN|exact BU|exact NF].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover].
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact BN|apply ArithmeticStructuralCallBounds.pair_monotone;[exact BU|apply reflexive]]].
Defined.
Lemma same_price P q b A F H S n r:ArithmeticGreedyResidualEndpoint.price P q (model b A F H S) n r=ArithmeticGreedyResidualEndpoint.price P q (model b Zero Zero Zero Zero) n r.
Proof. unfold ArithmeticGreedyResidualEndpoint.price;reflexivity. Qed.
Theorem read G P q N n t x u r L (MP:derives G (conditions P)) (M:derives G (frame q)) (MN:derives G (conditions N))
 (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x)) (NF:derives G (normal N n u))
 (H:derives G (next q n t x L r u)):derives G (result q (price P q n u r) n t x u).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (seed n u));intros J f A F B C m _ _ _ _ mm.
 rewrite ArithmeticGreedyResidualEndpoint.result_ren,price_ren;rewrite seed_ren in mm.
 pose (N':=model (seed (rename_term f n) (rename_term f u)) A F B C).
 unfold price;rewrite <-(same_price _ _ _ A F B C).
 refine (ArithmeticGreedyResidualEndpoint.read J (rename_parameters f P) (ren f q) N' (rename_term f n) (rename_term f t) (rename_term f x) (rename_term f u) (rename_term f r) (rename_term f L) _ _ _ _ _ _ _);[carry m MP conditions_rename|
 carry m M ArithmeticParallelPassObservation.frame_rename|exact mm|carry m T normal_rename|carry m X normal_rename|
 eapply recover;[carry m MN conditions_rename|carry m NF normal_rename|exact mm]|carry m H ArithmeticTypedSourceParallelContractum.next_rename].
Qed.
Definition extent V u r:=And (Le u (Exp (Succ V))) (Le r V).
Definition from_prefix G V Q n y u r (H:derives G (prefix V Q n y u r)):derives G (extent V u r).
Proof. eapply ex_elim;[exact H|];apply and_intro.
 - eapply ArithmeticNormalHistoryNodeSyntax.digit_range,ArithmeticNormalHistorySyntax.initial, and_right,here.
 - eapply ArithmeticNormalHistorySyntax.length_bound,and_right,here.
Defined.
Theorem from_next G q n t x L r u (H:derives G (next q n t x L r u)):derives G (extent (q 0) u r).
Proof. eapply ex_elim;[exact H|];eapply from_prefix;do 3 eapply and_right;apply here. Qed.
End ArithmeticGreedyBoundedEndpoint.
Print Assumptions ArithmeticGreedyBoundedEndpoint.read.
Print Assumptions ArithmeticGreedyBoundedEndpoint.from_next.
