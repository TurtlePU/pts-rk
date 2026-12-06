(** Introduce and use the original-proof induction hypothesis at a literal
    equality judgment. Its syntax fields are paid for by the input Tree. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require StagePacket.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticSourceJudgmentFields
 ArithmeticTypedSourceApplicationRules ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticSourceModelWitnesses
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticCallBounds ArithmeticBoundedDigits
 ArithmeticNaturalFunctionality ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Definition packet e z n x y := StagePacket.packet (sites e) z n x y.
Lemma packet_sub e z n x y s : subst_formula s (packet e z n x y) =
 packet (RoundLogic.mapped (subst_term s) e) (subst_term s z) (subst_term s n) (subst_term s x) (subst_term s y).
Proof. unfold packet; rewrite StagePacket.packet_sub. apply packet_ext; intros i; apply sites_sub. Qed.

Lemma endpoints G e z n x y n' x' y'
 (N : derives G (Eq n n')) (X : derives G (Eq x x')) (Y : derives G (Eq y y'))
 (P : derives G (packet e z n x y)) : derives G (packet e z n' x' y').
Proof.
 pose proof (eq_subst G n n' (packet (act S e) (shift_term z) (Var 0) (shift_term x) (shift_term y))) as A.
 pose proof (eq_subst G x x' (packet (act S e) (shift_term z) (shift_term n') (Var 0) (shift_term y))) as B.
 pose proof (eq_subst G y y' (packet (act S e) (shift_term z) (shift_term n') (shift_term x') (Var 0))) as C.
 unfold inst in A,B,C; rewrite !packet_sub,!instantiate_shift_term in A,B,C.
 unfold packet,sites,act,RoundLogic.mapped in A,B,C; rewrite !instantiate_shift_term in A,B,C.
 exact (C Y (B X (A N P))).
Qed.

Lemma introduce G e c j
 (go : forall J f a, mv G J f -> derives J (test (act f e) a (rn f c) (rn f j)) ->
   derives J (packet (act f e) (a 6) (a 5) (a 2) (a 3))) : derives G (Occurrence.task e c j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply (go _ (fun i=>7+i) Var); [apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.

Lemma nonsigned G e c tag t (distinct : tag_number tag <> tag_number ERefl) :
 derives G (Occurrence.task e c (unary tag t)).
Proof.
 apply introduce; intros J f a m T. apply false_elim.
 pose proof (and_left _ _ _ T) as E. rewrite ArithmeticArgumentPruning.unary_rename in E.
 eapply ArithmeticTreeDeductions.unary_distinct; [exact distinct|exact E].
Qed.

Theorem publish G e c d D x y A n
 (raw : derives G (model (e 0) (e 1) (Succ (e 0))))
 (num : derives G (fact (e 1) (Succ (e 0)) Natural [d;n]))
 (step : forall J f z, mv G J f ->
   derives J (Le (rn f c) (rn f (e 8))) ->
   derives J (ArithmeticBoundedDigits.digitF (rn f (e 14)) (rn f (e 13)) (position (act f e) (rn f c)) z) ->
   derives J (packet (act f e) z (rn f n) (rn f x) (rn f y))) :
 derives G (Occurrence.task e c (ej d D x y A)).
Proof.
 apply introduce; intros J f a m T.
 pose proof (and_left _ _ _ T) as E; rewrite ArithmeticTypedSourceApplicationRules.ej_rename in E.
 destruct (ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ E) as [hd [_ [hx [hy _]]]].
 pose proof (m _ raw) as M; rewrite model_rename in M.
 pose proof (m _ num) as N; rewrite fact_rename in N.
 pose (facts := and_right _ _ _ T).
 pose (nd := ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ hd (eq_reflexivity _ _) N).
 pose (same := ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ M nd (and_left _ _ _ facts)).
 pose (slot := and_right _ _ _ facts).
 eapply endpoints; [exact same|exact hx|exact hy|exact (step J f (a 6) m (and_left _ _ _ slot) (and_right _ _ _ slot))].
Qed.

Local Ltac part :=
 first [apply reflexive|
   lazymatch goal with |- derives ?G (Le ?s (pair_term ?l ?r)) =>
     first [apply (transitive G s l _); [part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
            apply (transitive G s r _); [part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]]
   end].

Theorem read G e c d D x y A n z (P : derives G (Occurrence.task e c (ej d D x y A)))
 (tree : derives G (fact (e 1) (Succ (e 0)) Tree [c;ej d D x y A]))
 (num : derives G (fact (e 1) (Succ (e 0)) Natural [d;n]))
 (within : derives G (Le c (e 8)))
 (bound : derives G (Le z (e 12)))
 (digit : derives G (ArithmeticBoundedDigits.digitF (e 14) (e 13) (position e c) z)) :
 derives G (packet e z n x y).
Proof.
 pose (a := fun i => nth i [d;D;x;y;A;n;z] Zero).
 assert (bill : forall i, i<7 -> derives G (Le (a i) (limit e))).
 { intros [|[|[|[|[|[|[|i]]]]]]] ok; try lia; cbn [a nth].
   7: exact (transitive _ _ _ _ bound (ArithmeticDigitBounds.extend_left _ _ _)).
   all: eapply transitive; [|apply ArithmeticAdditionCancellation.extend_right].
   6: exact (Payment.within _ _ _ _ _ 1 num).
   all: eapply transitive; [|exact (Payment.within _ _ _ _ _ 1 tree)].
   all: cbn [nth]; unfold ej,unary; part.
 }
 pose proof (ArithmeticUniversalBlocks.assigned 7 G (limit e) _ a bill P) as row.
 rewrite branch_sub in row. unfold branch,test,sites,position,RoundLogic.mapped in row.
 cbn beta in row; rewrite !ArithmeticLocalAssignments.assign_up in row.
 eapply imp_elim; [exact row|]. apply and_intro; [apply eq_reflexivity|].
 exact (and_intro _ _ _ num (and_intro _ _ _ within digit)).
Qed.
Print Assumptions publish.
Print Assumptions read.
