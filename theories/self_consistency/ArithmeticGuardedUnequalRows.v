(** Walk both original histories while they both have a predecessor.
    The first terminal digit reached invokes its own normality argument. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariant
 ArithmeticParallelHistoryInvariantSyntax ArithmeticGuardedUnequalClock ArithmeticParallelPassObservation ArithmeticWorkerBodyParallelProgram
 ArithmeticFusedSymbolicVectorClock ArithmeticBoundedDigitSubstitution ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticFusedZeroFrameProvider ArithmeticClauseRenaming.
Module ArithmeticGuardedUnequalRows.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticGuardedUnequalClock.ArithmeticGuardedUnequalClock.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Definition left (p:nat->term):=ArithmeticParallelHistoryInvariantSyntax.Config(p 0)(p 1)(p 10)(p 3)(p 2)(p 4)(ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Definition right(p:nat->term):=ArithmeticParallelHistoryInvariantSyntax.Config(p 5)(p 6)(p 10)(p 8)(p 7)(p 9)(ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Local Abbreviation rows:=ArithmeticParallelHistoryInvariant.rows.
Local Abbreviation step:=ArithmeticParallelHistoryInvariantSyntax.accepted.
Section Walk.
Variable support:list formula->(nat->term)->Type.
Variable moved:forall G p J f,mv G J f->support G p->support J (ren f p).
Variable left_rows:forall G p,support G p->derives G (rows(left p)).
Variable right_rows:forall G p,support G p->derives G (rows(right p)).
Variable left_end:forall G p,support G p->zero_case G p.
Variable right_end:forall G p i a b,support G p->derives G (inputs p (Succ i)Zero a b)->derives G (answer p).
Variable together:forall G p i j a b x y,support G p->derives G (inputs p (Succ i)(Succ j)a b)->
 derives G (step (left p)a x)->derives G (step (right p)b y)->derives G (edge p x y).
Definition both G p i j a b (m:support G p)(ih:derives G (level p i))(v:derives G (inputs p (Succ i)(Succ j)a b)):derives G (answer p).
Proof.
 eapply (ArithmeticParallelHistoryInvariant.open_previous G (left p)i a);[eapply and_left;exact v|exact (left_rows _ _ m)|eapply and_left;do 2 eapply and_right;exact v|].
 intros J f more x dx sx;pose (pm:=moved _ _ _ _ more m);pose proof(more _ v) as v1;rewrite inputs_ren in v1.
 pose proof(more _ ih) as l1;unfold level in l1;rewrite ArithmeticFusedSymbolicVectorClock.row_ren in l1.
 eapply (ArithmeticParallelHistoryInvariant.open_previous J (right(ren f p))(rn f j)(rn f b));[eapply and_left;eapply and_right;exact v1|exact (right_rows _ _ pm)|eapply and_left;do 3 eapply and_right;exact v1|].
 intros K g more1 y dy sy;pose (q:=ren g(ren f p));pose (pm1:=moved _ _ _ _ more1 pm);pose proof(more1 _ v1) as v2;rewrite inputs_ren in v2.
 pose proof(more1 _ l1) as l2;rewrite ArithmeticFusedSymbolicVectorClock.row_ren in l2.
 change (derives J (D (ren f p)(rn f i)x)) in dx. pose proof(more1 _ dx) as dx2;unfold D in dx2;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dx2.
 change (derives J (ArithmeticWorkerBodyParallelProgram.pass (ren f p 0)(ren f p 1)(ren f p 10)(rn f a)x)) in sx.
 pose proof(more1 _ sx) as sx2;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in sx2.
 eapply (use K q (rn g(rn f i))(rn g(rn f j))(rn g x)y l2);unfold inputs.
 apply and_intro;[apply ArithmeticCallBounds.forget_successor;eapply and_left;exact v2|].
 apply and_intro;[apply ArithmeticCallBounds.forget_successor;eapply and_left;eapply and_right;exact v2|].
 apply and_intro;[exact dx2|apply and_intro;[exact dy|eapply together;[exact pm1|exact v2|exact sx2|exact sy]]].
Qed.
Definition next G p i (m:support G p):next_case G p i.
Proof.
 intros j a b ih v;eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G j)| |].
 - unfold answer;rewrite <-(ArithmeticClauseRenaming.term_identity (p 4)),<-(ArithmeticClauseRenaming.term_identity (p 9));eapply (right_end _ (ren (fun z=>z)p) i a b);[exact (moved _ _ _ (fun z=>z) (fun F d=>under _ _ _ (eq_rect _ (derives G) d _ (eq_sym (ArithmeticInductionSyntax.rename_identity F)))) m)|].
   unfold inputs,D,E,edge,ren;repeat rewrite ArithmeticClauseRenaming.term_identity.
   eapply reindex;[apply eq_reflexivity|apply here|apply under;exact v].
 - eapply ex_elim;[apply here|];match goal with |-derives (?F::?K) _=>assert (l:mv G (F::K) S) by (intros F0 d;apply under,renaming,under;exact d) end.
   pose proof (l _ ih) as ih1;unfold level in ih1;rewrite ArithmeticFusedSymbolicVectorClock.row_ren in ih1.
   pose proof (l _ v) as v1;rewrite inputs_ren in v1.
   eapply (both _ (ren S p)(rn S i)(Var 0)(rn S a)(rn S b)(moved _ _ _ _ l m) ih1);eapply reindex;[apply eq_reflexivity|eapply and_right;apply here|exact v1].
Qed.
Theorem walk G p i j a b (m:support G p)(v:derives G (inputs p i j a b)):derives G (answer p).
Proof. eapply run;[intros J f l;exact (left_end _ _ (moved _ _ _ _ l m))|intros J f l k;exact (next _ _ _ (moved _ _ _ _ l m))|exact v]. Qed.
End Walk.
End ArithmeticGuardedUnequalRows.
Print Assumptions ArithmeticGuardedUnequalRows.walk.
