(** A real sweep fixes both leaf constructors. Its original declaration
    stamp and provenance survive the cap decrement in the same observers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticNormalConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedNormalCap ArithmeticRankedCompactRows ArithmeticRankStampConstructors ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStep ArithmeticUniformSweepWitness ArithmeticUniformSweepInduction ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation original:=ArithmeticUniformSweepNodeFrame.original.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation transition:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition endpoint G A p d n t l g h u a (E:derives G (Eq u a)) (O:derives G (output A p d n t l g h u)):derives G (output A p d n t l g h a).
Proof.
 pose proof (eq_subst G u a (output A (ren S p) (shift_term d) (shift_term n) (shift_term t) (shift_term l) (shift_term g) (shift_term h) (Var 0))) as K;unfold inst in K;rewrite !ArithmeticUniformSweepWitness.output_sub,!instantiate_shift_term in K.
 rewrite (ArithmeticUniformSweepWitness.output_ext A _ p _ _ _ _ _ _ _ (fun i=>instantiate_shift_term u (p i))),(ArithmeticUniformSweepWitness.output_ext A _ p _ _ _ _ _ _ _ (fun i=>instantiate_shift_term a (p i))) in K;exact (K E O).
Defined.
Definition fixed G q n s v u (M:derives G (frame q)) (O:derives G (obs q n (source (Leaf v) s) u)):derives G (Eq (source (Leaf v) s) u).
Proof.
 eapply (ArithmeticParallelPassFunctionality.split_obs G q n (source (Leaf v) s) u);[exact M|exact O|apply imp_intro,here|].
 intros K f mv k a b E;apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct K (ArithmeticNormalConstructors.leaf_tag v) (tag k));[destruct k,v;discriminate|destruct v;exact E].
Qed.
Definition lower G p v s d (M:derives G (models p)) (P:derives G (original p (Leaf v) s)) (D:derives G (Le d (s 0))) (SC:data G (Leaf v) (pars p) s):
 derives G (entry (pars p) d (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (grade (Leaf v) s) Zero).
Proof.
 pose (q:=pars p);pose (k:=Leaf v);pose (x:=ArithmeticRankedNormalCap.put d s);pose proof (and_left _ _ _ P) as old.
 assert (B:forall i,i<arity k->derives G (Le (ArithmeticRankedCompactRows.trim k s i) (q 0))) by
 (eapply ArithmeticRankedCompactRows.locals;[apply reflexive|exact (ArithmeticRankedCompactRows.field G q _ _ _ _ _ _ 0 old)|exact (ArithmeticRankedCompactRows.field G q _ _ _ _ _ _ 1 old)|exact (ArithmeticRankedCompactRows.field G q _ _ _ _ _ _ 2 old)|exact (ArithmeticRankedCompactRows.field G q _ _ _ _ _ _ 3 old)|exact SC]).
 assert (F:forall i,i<arity k->derives G (Le (x i) (q 0))) by (intros [|i] Z;[eapply transitive;[exact D|exact (B 0 Z)]|exact (B (S i) Z)]).
 assert (head:derives G (Le (query d (s 1) (source k s) (stamp k s) (grade k s) Zero) (q 0))).
 { eapply transitive;[|apply reflects;eapply and_left;exact old]. unfold query,invoke;cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact D|apply reflexive]]. }
 destruct v;[eapply (ArithmeticRankStampConstructors.install G (Leaf true) q x)|eapply (ArithmeticRankStampConstructors.install G (Leaf false) q x)];first [get M|exact F|exact head|apply eq_reflexivity|exact SC].
Defined.
Theorem advance G A p q v s d u (M:derives G (models p)) (Q:derives G (frame q)) (O:derives G (obs q (s 1) (source (Leaf v) s) u)) (P:derives G (original p (Leaf v) s)) (D:derives G (Le d (s 0))) (SC:data G (Leaf v) (pars p) s) (I:derives G (transition A p (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (grade (Leaf v) s) Zero (source (Leaf v) s) (stamp (Leaf v) s) Zero)):
 derives G (output A p d (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (grade (Leaf v) s) Zero u).
Proof.
 eapply endpoint;[exact (fixed G q (s 1) s v u Q O)|];eapply ArithmeticUniformSweepWitness.pack;[|exact I].
 apply and_intro;[apply and_intro;[exact (lower G p v s d M P D SC)|eapply and_right;exact P]|apply and_intro;[apply and_intro;[apply or_left,eq_reflexivity|apply imp_intro,or_left,here]|apply ArithmeticUniformSweepStep.identity]].
Qed.
End ArithmeticUniformSweepLeaves.
Print Assumptions ArithmeticUniformSweepLeaves.advance.
