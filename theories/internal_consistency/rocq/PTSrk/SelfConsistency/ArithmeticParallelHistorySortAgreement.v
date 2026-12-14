(** Two literal sweep histories with the same initial classifier and sort
    endpoints determine the same numeric sort, for arbitrary finite lengths. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticNaturalFunctionality ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership.
Module ArithmeticParallelHistorySortAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant.ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership.ArithmeticParallelHistoryMembership.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation shifted:=ArithmeticParallelPassObservation.ren.
Ltac twice H law:=let d:=fresh in let e:=fresh in
 pose proof (renaming _ _ S H) as d;rewrite law in d;
 pose proof (renaming _ _ S d) as e;rewrite law in e;do 2 apply under;exact e.
Definition pinned_closure G p n L l b a (M:derives G (frm p)):
 derives G (closure (config_at p n L l b (Pinned (unary TSort a)))).
Proof.
 do 2 apply all_intro;do 2 apply imp_intro.
 eapply (pinned_step _ (shifted S (shifted S p)) (shift_term (shift_term n)) (Var 1) (Var 0) (shift_term (shift_term a)));
 [twice M ArithmeticParallelPassObservation.frame_rename|apply under,here|apply here].
Defined.
Definition member_closure G p q n x b l L k K a (M:derives G (frm p)) (N:derives G (frm q)) (H:derives G (chain q n x b l L)):
 derives G (closure (config_at p n K k a (Member L (q 0) l))).
Proof.
 do 2 apply all_intro;do 2 apply imp_intro.
 eapply (member_closed _ (shifted S (shifted S p)) (shifted S (shifted S q)) (shift_term (shift_term n)) (shift_term (shift_term x)) (shift_term (shift_term b)));
 [twice M ArithmeticParallelPassObservation.frame_rename|twice N ArithmeticParallelPassObservation.frame_rename|twice H chain_rename|apply under,here|apply here].
Defined.
Definition sort_at G q n x b l L a (N:derives G (frm q)) (H:derives G (chain q n x b l L))
 (O:derives G (occurs L (q 0) l (unary TSort a))):derives G (Eq a b).
Proof.
 eapply at_member;[exact O|];intros K f m i j d.
 pose proof (m _ H) as h;rewrite chain_rename in h;pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 rewrite ArithmeticArgumentPruning.unary_rename in d;cbn [rename_formula];apply symmetry.
 eapply (ArithmeticTreeDeductions.unary_injective _ TSort).
 eapply (suffix K (config_at (shifted f q) (rename_term f n) (rename_term f L) (rename_term f l) (rename_term f b) (Pinned (unary TSort (rename_term f a)))) i (unary TSort (rename_term f a)));
 [apply pinned_closure;exact nn|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h)|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)|exact j|exact d|apply eq_reflexivity].
Defined.
Theorem intersect G p q n x y a b k l K L z (M:derives G (frm p)) (N:derives G (frm q))
 (A:derives G (chain p n x a k K)) (B:derives G (chain q n y b l L))
 (U:derives G (occurs K (p 0) k z)) (V:derives G (occurs L (q 0) l z)):derives G (Eq a b).
Proof.
 eapply (sort_at G q n y b l L a);[exact N|exact B|].
 eapply at_member;[exact U|];intros C f m i j d;rewrite occurs_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (m _ A) as h;rewrite chain_rename in h;pose proof (m _ B) as u;rewrite chain_rename in u.
 pose proof (m _ V) as v;rewrite occurs_rename in v;rewrite ArithmeticArgumentPruning.unary_rename.
 eapply (suffix C (config_at (shifted f p) (rename_term f n) (rename_term f K) (rename_term f k) (rename_term f a)
 (Member (rename_term f L) (rename_term f (q 0)) (rename_term f l))) i (rename_term f z));
 [exact (member_closure _ (shifted f p) (shifted f q) _ _ _ _ _ _ _ _ mm nn u)|
 exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h)|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)|exact j|exact d|exact v].
Qed.
Theorem sorts G p q n x a b k l K L (M:derives G (frm p)) (N:derives G (frm q))
 (A:derives G (chain p n x a k K)) (B:derives G (chain q n x b l L)):derives G (Eq a b).
Proof.
 eapply (intersect G p q n x x a b k l K L x);[exact M|exact N|exact A|exact B| |].
 - eapply put;[apply reflexive|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ A)].
 - eapply put;[apply reflexive|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ B)].
Qed.
Definition number G V R W S a b i j (M:derives G (model V R (Succ V))) (N:derives G (model W S (Succ W)))
 (E:derives G (Eq a b)) (A:derives G (fact R (Succ V) Natural [a;i])) (B:derives G (fact S (Succ W) Natural [b;j])):derives G (Eq i j).
Proof.
 assert (C:derives G (fact S (Succ W) Natural [a;j])) by
 (eapply ArithmeticFactTransport.transport;[|exact B];split;[apply symmetry;exact E|split;[apply eq_reflexivity|exact tt]]).
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite model_rename in m;pose proof (renaming _ _ Datatypes.S N) as n;rewrite model_rename in n.
 pose proof (renaming _ _ Datatypes.S A) as aa;rewrite fact_rename in aa;pose proof (renaming _ _ Datatypes.S C) as cc;rewrite fact_rename in cc.
 pose (Z:=Add V W);eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G Z (Succ Z))|].
 unfold shift_formula;cbn [rename_formula];eapply (ArithmeticNaturalFunctionality.natural_unique _ (shift_term Z) (Var 0) (shift_term a));[eapply and_right;apply here| |].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term V) (shift_term Z));[apply ArithmeticAdditionCancellation.extend_right|apply under;exact m|eapply and_right;apply here|apply under;exact aa].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term W) (shift_term Z));[apply ArithmeticDigitBounds.extend_left|apply under;exact n|eapply and_right;apply here|apply under;exact cc].
Defined.
Definition numeric G p q a b u v (M:derives G (frm p)) (N:derives G (frm q)) (E:derives G (Eq a b))
 (A:derives G (fact (p 1) (Succ (p 2)) Natural [a;u])) (B:derives G (fact (q 1) (Succ (q 2)) Natural [b;v])):derives G (Eq u v).
Proof. exact (number G (p 2) (p 1) (q 2) (q 1) a b u v (and_left _ _ _ M) (and_left _ _ _ N) E A B). Defined.
Theorem labels G p q n x a b k l K L u v (M:derives G (frm p)) (N:derives G (frm q))
 (A:derives G (chain p n x a k K)) (B:derives G (chain q n x b l L))
 (U:derives G (fact (p 1) (Succ (p 2)) Natural [a;u])) (V:derives G (fact (q 1) (Succ (q 2)) Natural [b;v])):derives G (Eq u v).
Proof. exact (numeric G p q a b u v M N (sorts G p q n x a b k l K L M N A B) U V). Qed.
End ArithmeticParallelHistorySortAgreement.
Print Assumptions ArithmeticParallelHistorySortAgreement.intersect.
Print Assumptions ArithmeticParallelHistorySortAgreement.sorts.
Print Assumptions ArithmeticParallelHistorySortAgreement.labels.
