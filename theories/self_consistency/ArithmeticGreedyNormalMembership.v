(** Membership anywhere in a history with an independently fixed endpoint
    is preserved by any genuine greedy step in any other pass table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership ArithmeticParallelHistorySortAgreement ArithmeticParallelNormalEndpoint ArithmeticFusedZeroFrameWitnesses ArithmeticLambdaWorkerProfile.
Module ArithmeticGreedyNormalMembership.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant.ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership.ArithmeticParallelHistoryMembership.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation shifted:=ArithmeticParallelPassObservation.ren.
Local Abbreviation fixed:=ArithmeticParallelPassObservation.fixed.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Definition journey p n x b l L:=ArithmeticNormalHistorySyntax.history (p 0) (p 5) n x b l L.
Lemma journey_rename p n x b l L f:rename_formula f (journey p n x b l L)=journey (shifted f p) (rename_term f n) (rename_term f x) (rename_term f b) (rename_term f l) (rename_term f L).
Proof. apply ArithmeticNormalHistorySyntax.history_rename. Qed.
Definition config p n L l b:=Config (p 0) (p 5) n L l b.
Local Ltac carry m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Definition nonzero G p q n x b l L i a u v (M:derives G (frm p)) (N:derives G (frm q)) (H:derives G (journey q n x b l L)) (P:derives G (pass p n u v)) (I:derives G (Le i l)) (D:derives G (digitF L (Succ (q 0)) i u)) (E:derives G (Eq i (Succ a))):derives G (occurs L (q 0) l v).
Proof.
 pose proof (left_equality G i (Succ a) l E I) as room;pose proof (ArithmeticNormalHistoryTraversal.digit_index G L (Succ (q 0)) i (Succ a) u E D) as d.
 eapply (open_previous G (config q n L l b (Pinned b)) a u);[exact room|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H|exact d|].
 intros K f m z Z A;rewrite occurs_rename;pose proof (m _ room) as j;cbn [rename_formula rename_term] in j.
 eapply (put K _ _ _ (rename_term f a));[eapply ArithmeticCallBounds.forget_successor;exact j|].
 eapply ArithmeticLambdaWorkerProfile.digit_value;[|exact Z]. eapply (ArithmeticParallelPassFunctionality.agree K (shifted f q) (shifted f p) (rename_term f n) (rename_term f u));[carry m N ArithmeticParallelPassObservation.frame_rename|carry m M ArithmeticParallelPassObservation.frame_rename|exact A|carry m P ArithmeticParallelPassObservation.actual_rename].
Defined.
Definition one G p q s n x b l L i u v (M:derives G (frm p)) (N:derives G (frm q)) (S0:derives G (frm s)) (B:derives G (fixed s n b)) (H:derives G (journey q n x b l L)) (P:derives G (pass p n u v)) (I:derives G (Le i l)) (D:derives G (digitF L (Succ (q 0)) i u)):derives G (occurs L (q 0) l v).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G i)| |].
 - pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H) as F;pose proof (ArithmeticNormalHistoryTraversal.finish _ _ L i u b (here _ _) (under _ _ _ D) (under _ _ _ F)) as U.
   eapply (put _ L (q 0) l Zero v);[apply ArithmeticOrderDeductions.zero|].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[apply symmetry;eapply (ArithmeticParallelNormalEndpoint.sealed _ s p n b u v);[apply under;exact S0|apply under;exact M|apply under;exact B|apply under;exact P|exact U]|apply under;exact F].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 i);[|apply here];unfold ArithmeticQuantifierBlocks.raise;rewrite occurs_rename.
   match goal with |-derives ?K _=>let g:=constr:(fun j=>1+j) in assert (m:ArithmeticFusedZeroFrameWitnesses.move G K g) by (intros X A;apply ArithmeticFusedZeroFrameWitnesses.raised,under;exact A) end.
   eapply (nonzero _ (shifted S p) (shifted S q));[carry m M ArithmeticParallelPassObservation.frame_rename|carry m N ArithmeticParallelPassObservation.frame_rename|carry m H journey_rename|carry m P ArithmeticParallelPassObservation.actual_rename|exact (m _ I)|carry m D bounded_digit_rename|apply here].
Defined.
Definition step G p q s n x b l L u v (M:derives G (frm p)) (N:derives G (frm q)) (S0:derives G (frm s)) (B:derives G (fixed s n b)) (H:derives G (journey q n x b l L)) (P:derives G (pass p n u v)) (O:derives G (occurs L (q 0) l u)):derives G (occurs L (q 0) l v).
Proof.
 eapply at_member;[exact O|];intros K f m i I D;rewrite occurs_rename.
 eapply (one _ (shifted f p) (shifted f q) (shifted f s));[carry m M ArithmeticParallelPassObservation.frame_rename|carry m N ArithmeticParallelPassObservation.frame_rename|carry m S0 ArithmeticParallelPassObservation.frame_rename|carry m B ArithmeticParallelPassObservation.fixed_rename|carry m H journey_rename|carry m P ArithmeticParallelPassObservation.actual_rename|exact I|exact D].
Defined.
Definition closed G p q s n x b l L k K a (M:derives G (frm p)) (N:derives G (frm q)) (S0:derives G (frm s)) (B:derives G (fixed s n b)) (H:derives G (journey q n x b l L)):derives G (closure (config p n K k a (Member L (q 0) l))).
Proof.
 do 2 apply all_intro;do 2 apply imp_intro;eapply (step _ (shifted S (shifted S p)) (shifted S (shifted S q)) (shifted S (shifted S s)) (shift_term (shift_term n)) (shift_term (shift_term x)) (shift_term (shift_term b)));[ArithmeticParallelHistorySortAgreement.twice M ArithmeticParallelPassObservation.frame_rename|ArithmeticParallelHistorySortAgreement.twice N ArithmeticParallelPassObservation.frame_rename|ArithmeticParallelHistorySortAgreement.twice S0 ArithmeticParallelPassObservation.frame_rename|ArithmeticParallelHistorySortAgreement.twice B ArithmeticParallelPassObservation.fixed_rename|ArithmeticParallelHistorySortAgreement.twice H journey_rename|apply under,here|apply here].
Defined.
Theorem contains G p q s n x y b k l K L (M:derives G (frm p)) (N:derives G (frm q)) (S0:derives G (frm s)) (B:derives G (fixed s n b)) (H:derives G (journey p n x y k K)) (J:derives G (journey q n x b l L)):derives G (occurs L (q 0) l y).
Proof.
 eapply (suffix G (config p n K k y (Member L (q 0) l)) k x);[exact (closed G p q s n x b l L k K y M N S0 B J)|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H|eapply ArithmeticNormalHistorySyntax.initial;exact H|apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact H|eapply put;[apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact J]].
Qed.
End ArithmeticGreedyNormalMembership.
Print Assumptions ArithmeticGreedyNormalMembership.contains.
