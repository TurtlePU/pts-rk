(** Finite greedy histories joined at a possibly nonnormal term have the
    same independently observed normal endpoints when both continuations
    have been produced. No comparison of history lengths is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticParallelPassObservation ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership ArithmeticNormalHistorySyntax ArithmeticGreedyNormalMembership ArithmeticParallelNormalEndpoint.
Module ArithmeticGreedyJoinedNormals.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant.ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership.ArithmeticParallelHistoryMembership ArithmeticGreedyNormalMembership.ArithmeticGreedyNormalMembership.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation shifted:=ArithmeticParallelPassObservation.ren.
Local Abbreviation fixed:=ArithmeticParallelPassObservation.fixed.
Local Ltac carry m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Definition normal_at G q s n x b l L a (N:derives G (frm q)) (S0:derives G (frm s)) (F:derives G (fixed s n a)) (H:derives G (journey q n x b l L)) (O:derives G (occurs L (q 0) l a)):derives G (Eq a b).
Proof.
 eapply at_member;[exact O|];intros K g m i I D;cbn [rename_formula];apply symmetry.
 pose proof (m _ H) as hh;rewrite journey_rename in hh.
 eapply (suffix K (config (shifted g q) (rename_term g n) (rename_term g L) (rename_term g l) (rename_term g b) (Pinned (rename_term g a))) i (rename_term g a));[|eapply ArithmeticNormalHistorySyntax.trace_rows;exact hh|eapply ArithmeticNormalHistorySyntax.initial;exact hh|exact I|exact D|apply eq_reflexivity].
 eapply (ArithmeticParallelNormalEndpoint.seal _ (shifted g s) (shifted g q));[carry m S0 ArithmeticParallelPassObservation.frame_rename|carry m N ArithmeticParallelPassObservation.frame_rename|carry m F ArithmeticParallelPassObservation.fixed_rename].
Defined.
Theorem meet G p q s t n x y a b k l K L z (M:derives G (frm p)) (N:derives G (frm q)) (I:derives G (frm s)) (J:derives G (frm t)) (FA:derives G (fixed s n a)) (FB:derives G (fixed t n b)) (A:derives G (journey p n x a k K)) (B:derives G (journey q n y b l L)) (U:derives G (occurs K (p 0) k z)) (V:derives G (occurs L (q 0) l z)):derives G (Eq a b).
Proof.
 eapply (normal_at G q s n y b l L a N I FA B);eapply at_member;[exact U|]. intros C f m i j d;rewrite occurs_rename.
 pose proof (m _ A) as hh;rewrite journey_rename in hh.
 eapply (suffix C (config (shifted f p) (rename_term f n) (rename_term f K) (rename_term f k) (rename_term f a) (Member (rename_term f L) (rename_term f (q 0)) (rename_term f l))) i (rename_term f z));[|eapply ArithmeticNormalHistorySyntax.trace_rows;exact hh|eapply ArithmeticNormalHistorySyntax.initial;exact hh|exact j|exact d|carry m V occurs_rename].
 eapply (closed _ (shifted f p) (shifted f q) (shifted f t) _ (rename_term f y) (rename_term f b));[carry m M ArithmeticParallelPassObservation.frame_rename|carry m N ArithmeticParallelPassObservation.frame_rename|carry m J ArithmeticParallelPassObservation.frame_rename|carry m FB ArithmeticParallelPassObservation.fixed_rename|carry m B journey_rename].
Qed.
Theorem joined G p q r v s t n x y z a b i j k l I J K L (P:derives G (frm p)) (Q:derives G (frm q)) (R:derives G (frm r)) (V:derives G (frm v)) (S0:derives G (frm s)) (T:derives G (frm t)) (FA:derives G (fixed s n a)) (FB:derives G (fixed t n b)) (X:derives G (journey p n x z i I)) (Y:derives G (journey q n y z j J)) (A:derives G (journey r n x a k K)) (B:derives G (journey v n y b l L)):derives G (Eq a b).
Proof. eapply (meet G r v s t n x y a b k l K L z R V S0 T FA FB A B);[exact (contains G p r s n x z a i k I K P R S0 FA X A)|exact (contains G q v t n y z b j l J L Q V T FB Y B)]. Qed.
End ArithmeticGreedyJoinedNormals.
Print Assumptions ArithmeticGreedyJoinedNormals.joined.
