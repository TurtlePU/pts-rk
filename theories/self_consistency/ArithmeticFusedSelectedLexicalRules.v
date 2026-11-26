(** The lexical position survives arbitrary generated copies and the two
    retained binders. A later beta needs its two classifier equalities to
    run; transferring the actual surviving occurrence needs no new premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepSite ArithmeticRankedLabelViews
 ArithmeticUniformSweepStep ArithmeticOffsetShiftEnvelopes ArithmeticSelectedStampViews ArithmeticSelectedStampProgram
 ArithmeticFusedSelectedLexical ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedLexicalRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticFusedSelectedLexical.ArithmeticFusedSelectedLexical
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation carries:=ArithmeticUniformSweepStep.carries.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. 
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Definition depth_room G A p q d k s u (S:site G A p q d k s u):derives G (Le (s 1)(rank p)).
Proof.
 exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) (s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k) 1
 (and_left _ _ _ (ArithmeticUniformSweepSite.parent S))).
Defined.
Definition transport G p n t l u a (P:derives G (position p n t l))(N:derives G (Le n (rank p)))
 (V:derives G (Le (p 17)(rank p)))(U:derives G (carries p n t l u a)):derives G (position p n u a).
Proof.
 eapply open_position;[exact P|];intros J f i m inside at_pos;rewrite position_ren.
 eapply (pack J (ren f p)(rn f n)(rn f u)(rn f a)i inside);apply and_intro;[eapply and_left;exact at_pos|].
 pose proof (m _ U) as pass;rewrite ArithmeticUniformSweepStep.carries_ren in pass.
 pose proof (m _ N) as depth;cbn [rename_formula] in depth;rewrite ArithmeticUniformStampObservers.rank_ren in depth.
 pose proof (m _ V) as grade;cbn [rename_formula] in grade;rewrite ArithmeticUniformStampObservers.rank_ren in grade.
 eapply ArithmeticUniformSweepStep.use;[exact pass|eapply transitive;[exact inside|exact depth]|exact grade|exact inside|eapply and_right;exact at_pos].
Defined.

Definition child_positions p b v s:=And (position p (s 1)(s 2)(s 4))
 (position p (next (node (shape b v))(s 1))(s 3)(s 5)).
Lemma child_ren p b v s f:rename_formula f (child_positions p b v s)=child_positions (ren f p)b v (ren f s).
Proof. unfold child_positions;cbn [rename_formula];rewrite !position_ren,next_rename;reflexivity. Qed.
Definition children G p b v s (M:derives G (models p))
 (P:derives G (position p (s 1)(source (shape b v)s)(stamp (shape b v)s))):derives G (child_positions p b v s).
Proof.
 eapply open_position;[exact P|];intros J f i m inside seen;rewrite child_ren.
 rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in seen.
 pose proof (m _ M) as cfg;rewrite ArithmeticUniformStampObservers.models_ren in cfg.
 pose (a:=ren f p);pose (c:=ren f s);pose (level:=and_left _ _ _ seen);pose (selection:=and_right _ _ _ seen).
 assert (tables:derives J (ArithmeticSelectedStampProgram.model (guard a)(a 6)(Succ(ArithmeticOffsetShiftEnvelopes.limit(a 1)))(a 9))) by field cfg.
 destruct b.
 - pose (parts:=ArithmeticSelectedStampViews.binder J (guard a)(a 9)(ArithmeticOffsetShiftEnvelopes.limit(a 1))(a 6)(c 1)i(c 2)(c 3)(c 4)(c 5)(grade (shape true v)c)(c 10)(a 17)v tables ltac:(destruct v;exact selection)).
   apply and_intro.
   + eapply (pack J a _ _ _ i inside);apply and_intro;[exact level|eapply and_left;exact parts].
   + destruct v. all: apply (pack J a (Succ(c 1))(c 3)(c 5)(Succ i) (ArithmeticSuccessorDeductions.successor_monotone _ _ _ inside));
      apply and_intro;[|eapply and_right;exact parts].
     all:eapply transitivity;[apply arithmetic,addition_successor|eapply transitivity;[apply successor;exact level|apply symmetry,arithmetic,addition_successor]].
 - pose (parts:=ArithmeticSelectedStampViews.application J (guard a)(a 9)(ArithmeticOffsetShiftEnvelopes.limit(a 1))(a 6)(c 1)i(c 2)(c 3)(c 4)(c 5)(grade (shape false v)c)(a 17)tables ltac:(destruct v;exact selection)).
   destruct v;apply and_intro;apply (pack J a _ _ _ i inside);apply and_intro;first [exact level|eapply and_left;exact parts|eapply and_right;exact parts].
Defined.
End ArithmeticFusedSelectedLexicalRules.
Print Assumptions ArithmeticFusedSelectedLexicalRules.children.
Print Assumptions ArithmeticFusedSelectedLexicalRules.transport.
