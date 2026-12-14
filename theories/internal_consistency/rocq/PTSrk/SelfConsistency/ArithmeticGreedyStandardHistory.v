(** Standardize a whole original-beta history in one fixed set of tables.
    Each prefix retains its actual Standard cost and its original scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyStandardAdvance ArithmeticGreedyStandardCount ArithmeticGreedyStandardHistorySyntax ArithmeticGreedyStandardHistoryStep ArithmeticAffineIterationEnvelope ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNormalHistoryTraversal ArithmeticNormalHistorySyntax ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticStandardIdentity ArithmeticStandardBounds ArithmeticStandardBoundedPrefix ArithmeticStandardChainSyntax ArithmeticConstructedStandardReadback ArithmeticConstructedStandardReadbackSyntax ArithmeticHistoryStandardOutput ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticCheckerProgram ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedyStandardHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticGreedyStandardHistorySyntax.ArithmeticGreedyStandardHistorySyntax ArithmeticGreedyStandardHistoryStep.ArithmeticGreedyStandardHistoryStep ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Definition config (p:nat->term):=ArithmeticParallelHistoryInvariantSyntax.Config (p 6) (p 7) (p 13) (p 12) (p 11) (p 15) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Definition finish G p (F:settings G p):derives G (level p Zero).
Proof.
 apply build;intros K f m k z J D A;pose (q:=ren f p);pose proof (lift _ _ _ _ m F) as ff.
 pose proof (ArithmeticNormalHistoryTraversal.digit_unique K (q 12) (Succ(q 6)) Zero z (q 15) D (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (steps ff))) as eq.
 eapply (ArithmeticGreedyStandardHistoryStep.enlarge K q (q 15) k);[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact J]|exact (retarget K q _ _ _ eq A)].
Defined.
Definition extend G p i (F:settings G p) (P:derives G (level p i)):derives G (level p (Succ i)).
Proof.
 apply build;intros K f m k z J D A;pose (q:=ren f p);pose (a:=rename_term f i);pose proof (lift _ _ _ _ m F) as ff.
 assert (J1:derives K (Le (Succ a) (q 11))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact J]).
 assert (EQ:derives K (Eq (Add k (Succ a)) (Add (Succ k) a))) by (eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor]).
 pose proof (ArithmeticOrderDeductions.left_equality _ _ _ _ EQ J) as J2.
 assert (J3:derives K (Le (Succ k) (q 11))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact J2]).
 eapply (ArithmeticParallelHistoryInvariant.open_previous K (config q) a z);[exact J1|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (steps ff))|exact D|].
 intros C g h v V E;rewrite goal_rename;pose (r:=ren g q).
 pose proof (h _ (m _ P)) as pp;rewrite !level_rename in pp;pose proof (h _ A) as aa;rewrite reach_rename in aa.
 eapply (use C r _ (Succ (rename_term g k)) v pp);[exact (h _ J2)|exact V|].
 exact (advance C r (rename_term g z) v (rename_term g k) (lift _ _ _ _ h ff) (h _ J3) E aa).
Defined.
Definition standard G p (F:settings G p) (Start:derives G (reach p (p 14) Zero)):derives G (goal p).
Proof.
 assert (H:derives G (All (property p))).
 {apply induct;[apply level_bounded|rewrite inst_property;exact (finish G p F)|rewrite next_property;apply all_intro,imp_intro].
 match goal with |-derives ?C _=>assert (m:mv G C S) by (intros A P;apply under,renaming;exact P) end.
 exact (extend _ (ren S p) (Var 0) (lift _ _ _ _ m F) (here _ _)). }
 pose proof (all_elim _ _ (p 11) H) as I;rewrite inst_property in I;eapply (use G p (p 11) Zero (p 14) I);[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (steps F))|exact Start].
Defined.
Definition seed G p (F:settings G p) (SC:derives G (fact (p 9) (Succ(p 8)) Scope [p 13;p 14])) (Room:derives G (Le (ArithmeticStandardBounds.limit (p 8)) (p 0))):derives G (reach p (p 14) Zero).
Proof.
 pose proof (ArithmeticGreedyStandardAdvance.models (core F)) as M.
 apply and_intro;[exact (ArithmeticGreedyStandardAdvance.scoped (core F))|eapply ArithmeticStandardBoundedPrefix.introduce;[apply zero|]].
 exact (ArithmeticStandardIdentity.identity G (p 8) (p 9) (p 0) (p 2) (Succ(p 0)) (p 3) (p 0) (p 4) (p 13) (p 14) (original F) (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ M) (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ M) Room Room SC).
Defined.
Theorem readback G p (F:settings G p) (SC:derives G (fact (p 9) (Succ(p 8)) Scope [p 13;p 14])) (Room:derives G (Le (ArithmeticStandardBounds.limit (p 8)) (p 0)))
 (Normal:derives G (ArithmeticNormalizedFacts.fact (p 2) (Succ(p 0)) ArithmeticNormalizedProgram.Normal [p 13;p 15])):derives G (ArithmeticConstructedStandardReadbackSyntax.package (p 0) (p 13) (p 14) (p 15)).
Proof.
 pose proof (and_right _ _ _ (standard G p F (seed G p F SC Room))) as H;unfold ArithmeticStandardBoundedPrefix.result in H;eapply ex_elim;[exact H|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) S) by (intros X h;apply under,renaming;exact h) end.
 pose (q:=ren S p);pose proof (lift _ _ _ _ m F) as ff.
 eapply (ArithmeticConstructedStandardReadback.from_point _ (q 0) (q 1) (q 2) (q 3) (q 4) (q 13) (q 14) (Var 0) (q 15));apply and_intro;[exact (ArithmeticGreedyStandardAdvance.models (core ff))|apply and_intro;[eapply and_right;apply here|pose proof (m _ Normal) as z;rewrite ArithmeticNormalizedFacts.fact_rename in z;exact z]].
Qed.
End ArithmeticGreedyStandardHistory.
Print Assumptions ArithmeticGreedyStandardHistory.standard.
Print Assumptions ArithmeticGreedyStandardHistory.readback.
