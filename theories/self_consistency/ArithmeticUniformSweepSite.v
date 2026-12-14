(** Data carried by one original constructor while looking inside the two
    actual child passes. Scope of either discarded output is derived from
    the pass itself. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepChildren ArithmeticUniformSweepWitness ArithmeticUniformSweepInduction ArithmeticUniformSweepLeaves ArithmeticObservedPassScope ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepSite.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation original:=ArithmeticUniformSweepNodeFrame.original.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Definition supplied (p q:fs) d:=And (models p) (And (frame q) (And (Le d (p 2)) (Le (cost q) (p 1)))).
(** Each actual pass operator supplies its eight observer coordinates.
    This mode of the motive permits fixed auxiliary tables and parameter
    equalities to be carried through all local witnesses. *)
Definition settings (p q:fs) (i:nat):=match i with 0=>q 0|1=>q 1|2=>q 2|3=>q 3|4=>q 4|5=>q 5|6=>q 6|7=>q 7|S (S (S (S (S (S (S (S (j))))))))=>p j end.
Definition allowed A p q:=ArithmeticRankedOccurrenceInduction.test A (settings p q) (Succ(Succ Zero)) Zero Zero Zero Zero Zero.
Lemma allowed_ren A p q f:rename_formula f (allowed A p q)=allowed A (ren f p) (ren f q).
Proof. unfold allowed;rewrite ArithmeticRankedOccurrenceInduction.test_rename;apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|[|[|[|[|[|i]]]]]]]];reflexivity. Qed.
Definition initial A p k (s:fs):=origin A p (s 1) (source k s) (stamp k s) (grade k s) (flag k).
Definition answer A p d k (s:fs) u:=output A p d (s 1) (source k s) (stamp k s) (grade k s) (flag k) u.
Definition results A p d k (s:fs) x y l r h j:=And (ArithmeticUniformSweepWitness.payload A p d (s 1) (s 2) (s 4) (s 6) (first_flag k s) x l h)
 (ArithmeticUniformSweepWitness.payload A p d (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s) y r j).
Record site G A (p q:fs) d k s u:=Site {
 supplied0:derives G (supplied p q d);
 enabled:derives G (allowed A p q);
 checked:data G k (pars p) s;
 clauses:derives G (constraints k s);
 cap:derives G (Eq (s 0) (Succ d));
 parent:derives G (original p k s);
 before:derives G (initial A p k s);
 source_scoped:derives G (scope p (s 1) (source k s));
 real:derives G (obs q (s 1) (source k s) u)
}.
Arguments enabled {G A p q d k s u} _.
Arguments supplied0 {G A p q d k s u} _.
Arguments checked {G A p q d k s u} _.
Arguments clauses {G A p q d k s u} _.
Arguments cap {G A p q d k s u} _.
Arguments parent {G A p q d k s u} _.
Arguments before {G A p q d k s u} _.
Arguments source_scoped {G A p q d k s u} _.
Arguments real {G A p q d k s u} _.
Lemma supplied_ren p q d f:rename_formula f (supplied p q d)=supplied (ren f p) (ren f q) (rn f d).
Proof. unfold supplied;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.models_ren,ArithmeticParallelPassObservation.frame_rename,ArithmeticObservedPassScope.cost_ren;reflexivity. Qed.
Lemma answer_ren A p d k s u f:rename_formula f (answer A p d k s u)=answer A (ren f p) (rn f d) k (ren f s) (rn f u).
Proof. unfold answer;rewrite ArithmeticUniformSweepWitness.output_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename;reflexivity. Qed.
Lemma results_ren A p d k s x y l r h j f:rename_formula f (results A p d k s x y l r h j)=results A (ren f p) (rn f d) k (ren f s) (rn f x) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j).
Proof. unfold results;cbn [rename_formula];rewrite !ArithmeticUniformSweepWitness.payload_ren,next_rename;destruct k as [[]|[]|[]];reflexivity. Qed.
Definition lift G A p q d k s u K f (m:ext G K f) (S:site G A p q d k s u):site K A (ren f p) (ren f q) (rn f d) k (ren f s) (rn f u).
Proof.
 destruct S as [U B C T E P O N R];constructor.
 - pose proof (m _ U) as H;rewrite supplied_ren in H;exact H.
 - pose proof (m _ B) as H;rewrite allowed_ren in H;exact H.
 - destruct k as [[]|[]|[]];cbn [data] in C|-*.
   1-2:pose proof (m _ C) as H;rewrite ArithmeticCheckerFacts.fact_rename in H;cbn [map] in H;rewrite ArithmeticRankStampShiftFrame.source_rename in H;exact H.
   all:destruct C as [L R0];split;match goal with |-left _ _ _ _=>pose proof (m _ L) as H|_=>pose proof (m _ R0) as H end;unfold left,right,entry in H|-*;rewrite ArithmeticRankedRedexProgram.fact_rename in H;exact H.
 - destruct k as [[]|[]|[]];exact (m _ T).
 - exact (m _ E).
 - pose proof (m _ P) as H;unfold original in H;rewrite ArithmeticUniformStampObservers.row_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in H;exact H.
 - pose proof (m _ O) as H;unfold initial in H;rewrite ArithmeticUniformSweepWitness.origin_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in H;exact H.
 - pose proof (m _ N) as H;unfold scope in H;rewrite ArithmeticCheckerFacts.fact_rename in H;cbn [map] in H;rewrite ArithmeticRankStampShiftFrame.source_rename in H;exact H.
 - pose proof (m _ R) as H;rewrite ArithmeticParallelPassObservation.obs_rename,ArithmeticRankStampShiftFrame.source_rename in H;exact H.
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition destination G p q d n t u (S:derives G (supplied p q d)) (N:derives G (scope p n t)) (O:derives G (obs q n t u)):derives G (scope p n u).
Proof. pose proof (and_left _ _ _ S) as M;eapply (ArithmeticObservedPassScope.destination G q (p 1) (p 3) (p 1) (p 3) n t u);first [exact N|exact O|get M|get S]. Defined.
Definition right_scope G A p q d b v s u y (S:site G A p q d (shape b v) s u) (O:derives G (obs q (next (node (shape b v)) (s 1)) (s 3) y)):derives G (scope p (next (node (shape b v)) (s 1)) y).
Proof. pose proof (supplied0 S) as M;pose proof (ArithmeticScopeViews.node_children G (node (shape b v)) (p 1) (p 3) (s 1) (s 2) (s 3) (and_left _ _ _ (and_left _ _ _ M)) ltac:(destruct b,v;exact (source_scoped S))) as children;eapply destination;[exact M|eapply and_right;exact children|exact O]. Defined.
End ArithmeticUniformSweepSite.
Print Assumptions ArithmeticUniformSweepSite.right_scope.
