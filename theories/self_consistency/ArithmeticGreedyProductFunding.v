(** A scoped product and the funded length of its given greedy history
    construct both projected histories, with no readback or terminal guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassObservation ArithmeticParallelRoundSyntax ArithmeticParallelRoundResources ArithmeticParallelRoundStep ArithmeticParallelRounds ArithmeticParallelRoundsCertificate ArithmeticParallelRoundSortAgreement ArithmeticNormalHistorySyntax ArithmeticSourceModelWitnesses ArithmeticGreedyProductProjection.
Module ArithmeticGreedyProductFunding.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGreedyProductProjection.ArithmeticGreedyProductProjection.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation world:=ArithmeticParallelRoundSortAgreement.world.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation prep:=ArithmeticParallelPassBounds.ready.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Definition input G U R h M b T j w l n t q (O:derives G (model U R (Succ U))) (F:derives G (prep M q)) (Tower:derives G (seg h M b T)) (Paid:derives G (Le (last j l) h)) (Start:derives G (digit T b j w)) (B:derives G (Le (Add n t) w)) (S0:derives G (fact R (Succ U) Scope [n;t])):derives G (trace (ArithmeticParallelPassBounds.runs M) (q 4) n t l).
Proof.
 pose proof (ArithmeticParallelRoundsCertificate.scoped_input G h M b T n q t l j w U R F O Tower Paid Start B S0) as i.
 pose proof (ArithmeticParallelRounds.run G h M b T n q l j w t F Tower i) as H.
 unfold trace,ArithmeticClauseFormula.up;rewrite ArithmeticParallelPassBounds.runs_rename;exact H.
Defined.
Definition body_size G n A B w (F:derives G (Le (Add n (Pi A B)) w)):derives G (Le (Add (Succ n) B) w).
Proof. eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|]. eapply left_equality;[apply arithmetic,addition_successor|]. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,second_bound|exact F]. Defined.
Theorem local G U R h M b T j w l n A B y L p q (O:derives G (model U R (Succ U))) (F:derives G (prep M q)) (P:derives G (fr p)) (Tower:derives G (seg h M b T)) (Paid:derives G (Le (last j l) h)) (Start:derives G (digit T b j w)) (Size:derives G (Le (Add n (Pi A B)) w)) (S0:derives G (fact R (Succ U) Scope [n;Pi A B])) (H:derives G (hist (p 0) (p 5) n (Pi A B) y l L)):derives G (projected (ArithmeticParallelPassBounds.runs M) (q 4) n A B y l).
Proof.
 pose proof (ArithmeticScopeViews.node_children G PiNode U R n A B O S0) as sc.
 eapply (pair G p (world M q) n A B y l L);[exact P|exact (ArithmeticParallelRoundSortAgreement.frame G M q F)|exact H| |].
 - eapply (input G U R h M b T j w l n A q);[exact O|exact F|exact Tower|exact Paid|exact Start|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,first_bound|exact Size]|eapply and_left;exact sc].
 - eapply (input G U R h M b T j w l (Succ n) B q);[exact O|exact F|exact Tower|exact Paid|exact Start|exact (body_size G n A B w Size)|eapply and_right;exact sc].
Qed.
Theorem funded G U R h M b T j w l n A B y L p X (O:derives G (model U R (Succ U))) (P:derives G (fr p)) (Tower:derives G (seg h M b T)) (Paid:derives G (Le (last j l) h)) (Start:derives G (digit T b j w)) (Size:derives G (Le (Add n (Pi A B)) w)) (S0:derives G (fact R (Succ U) Scope [n;Pi A B])) (H:derives G (hist (p 0) (p 5) n (Pi A B) y l L))
 (use:forall K f q,ext G K f->derives K (fr q)->derives K (projected (q 0) (q 5) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f y) (rename_term f l))->derives K (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticParallelPassModels.all_tables G M);intros K f q m _ Q;eapply (use K f (world (rename_term f M) q));[exact m|apply ArithmeticParallelRoundSortAgreement.frame;exact Q|].
 pose proof (m _ O) as oo;rewrite model_rename in oo;pose proof (m _ P) as pp;rewrite ArithmeticParallelPassObservation.frame_rename in pp;pose proof (m _ Tower) as tw;rewrite ArithmeticTowerRowSyntax.segment_rename in tw;pose proof (m _ Start) as st;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in st.
 pose proof (m _ Size) as sz;cbn [rename_formula rename_term] in sz;rewrite binary_rename in sz;pose proof (m _ S0) as ss;rewrite fact_rename in ss;cbn [map] in ss;rewrite binary_rename in ss;pose proof (m _ H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename,binary_rename in hh.
 eapply (local K (rename_term f U) (rename_term f R) (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f j) (rename_term f w) (rename_term f l) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f y) (rename_term f L) (ren f p) q);[exact oo|exact Q|exact pp|exact tw|exact (m _ Paid)|exact st|exact sz|exact ss|exact hh].
Qed.
End ArithmeticGreedyProductFunding.
Print Assumptions ArithmeticGreedyProductFunding.funded.
