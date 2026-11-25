(** The three pass observers are independent. Only their physical carrier
    and pass-table coordinates enter the bounded row. Slot 10 is their
    common normal target. The zero-digit base also identifies this target
    with the ordinary substitution of the terminal operands. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSubstitutionCrossModel ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelPassObservation ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant
 ArithmeticFusedZeroFrameWitnesses ArithmeticBoundedDigitSubstitution ArithmeticGuardedSubstitutionSweep ArithmeticGuardedJointHistorySyntax.
Module ArithmeticGuardedJointHistoryFrames.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Inductive role:=Body|Argument|Subject.
Definition coord r j:=match j with 0=>match r with Body=>2|Argument=>4|Subject=>8 end
 | 5=>match r with Body=>13|Argument=>14|Subject=>9 end
 | _=>match r with Body=>19+3*j|Argument=>20+3*j|Subject=>21+3*j end end.
Definition observer r (p:nat->term) j:=p (coord r j).
Definition body_history (p:nat->term):=hist (p 2)(p 13)(Succ(p 0))(p 17)(p 15)(p 1)(p 3).
Definition arg_history (p:nat->term):=hist (p 4)(p 14)(p 0)(p 18)(p 16)(p 1)(p 5).
Record observed G N p (ordinary:bool):=Observed {
 normal_model:derives G (conditions N);
 terminal_normal:derives G (nf N (p 0)(p 10));
 body_frame:derives G (frame (observer Body p));
 arg_frame:derives G (frame (observer Argument p));
 subject_frame:derives G (frame (observer Subject p));
 raw_model:derives G (model (p 6)(p 7)(Succ(p 6)));
 scope_model:derives G (model (p 11)(p 12)(Succ(p 11)));
 body_rows:derives G (body_history p);
 arg_rows:derives G (arg_history p);
 terminal:if ordinary then derives G (raw (p 6)(p 7)(p 15)(p 16)(p 10)) else unit }.
Arguments normal_model G N p {ordinary} _.
Arguments terminal_normal G N p {ordinary} _.
Arguments body_frame G N p {ordinary} _.
Arguments arg_frame G N p {ordinary} _.
Arguments subject_frame G N p {ordinary} _.
Arguments raw_model G N p {ordinary} _.
Arguments scope_model G N p {ordinary} _.
Arguments body_rows G N p {ordinary} _.
Arguments arg_rows G N p {ordinary} _.
Arguments terminal G N p {ordinary} _.
Definition fixed G N p:=observed G N p true.
Definition Fixed G N p:=Observed G N p true.
Definition terminal_raw G N p (v:fixed G N p):=terminal G N p v.
Definition raise_observed G N p J f (m:mv G J f){ordinary}(v:observed G N p ordinary):observed J (rename_parameters f N)(ren f p) ordinary.
Proof. destruct v as [nm nf0 mb ma ms mr mt bh ah s];constructor.
 - rewrite <-conditions_rename;apply m;exact nm.
 - pose proof (m _ nf0) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - pose proof (m _ mb) as z;rewrite frame_rename in z;exact z.
 - pose proof (m _ ma) as z;rewrite frame_rename in z;exact z.
 - pose proof (m _ ms) as z;rewrite frame_rename in z;exact z.
 - pose proof (m _ mr) as z;rewrite model_rename in z;exact z.
 - pose proof (m _ mt) as z;rewrite model_rename in z;exact z.
 - pose proof (m _ bh) as z;unfold body_history in z;rewrite ArithmeticNormalHistorySyntax.history_rename in z;exact z.
 - pose proof (m _ ah) as z;unfold arg_history in z;rewrite ArithmeticNormalHistorySyntax.history_rename in z;exact z.
 - destruct ordinary;[pose proof (m _ s) as z;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in z;exact z|exact tt].
Defined.
Definition raise G N p J f (m:mv G J f)(v:fixed G N p):fixed J (rename_parameters f N)(ren f p):=raise_observed _ _ _ _ _ m v.
Definition zero G N p (v:fixed G N p):derives G (level p Zero).
Proof.
 apply introduce;intros J f m b a t u L d;destruct (raise _ _ _ _ _ m v) as [nm nf0 mb ma ms mr mt bh ah e].
 pose (d1:=and_right _ _ _ d);pose (d2:=and_right _ _ _ d1);pose (d3:=and_right _ _ _ d2).
 pose (h:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ d3)))).
 pose (eqb:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (and_left _ _ _ d1)(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ bh)).
 pose (eqa:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (and_left _ _ _ d2)(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ ah)).
 eapply transitivity;[exact (ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h))|].
 eapply ArithmeticSubstitutionCrossModel.unique;[exact mr|exact mr| |exact e].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ d3)];repeat first [split|exact eqa|exact eqb|apply eq_reflexivity|exact tt].
Qed.
Definition prior_body G p i b goal (rows:derives G (body_history p))(bound:derives G (Le (Succ i)(p 1)))(digit:derives G (body_digit p (Succ i)b))
 (go:forall J f,mv G J f->forall c,derives J (body_digit (ren f p)(rn f i)c)->derives J (actual (observer Body (ren f p))(Succ(rn f (p 0)))(rn f b)c)->derives J (rename_formula f goal)):derives G goal.
Proof.
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config (p 2)(p 13)(Succ(p 0))(p 3)(p 1)(p 15)(ArithmeticParallelHistoryInvariantSyntax.Pinned Zero)).
 eapply (ArithmeticParallelHistoryInvariant.open_previous G cfg i b);[exact bound|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ rows)|exact digit|exact go].
Defined.
Definition prior_arg G p i a goal (rows:derives G (arg_history p))(bound:derives G (Le (Succ i)(p 1)))(digit:derives G (arg_digit p (Succ i)a))
 (go:forall J f,mv G J f->forall c,derives J (arg_digit (ren f p)(rn f i)c)->derives J (actual (observer Argument (ren f p))(rn f (p 0))(rn f a)c)->derives J (rename_formula f goal)):derives G goal.
Proof.
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config (p 4)(p 14)(p 0)(p 5)(p 1)(p 16)(ArithmeticParallelHistoryInvariantSyntax.Pinned Zero)).
 eapply (ArithmeticParallelHistoryInvariant.open_previous G cfg i a);[exact bound|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ rows)|exact digit|exact go].
Defined.
End ArithmeticGuardedJointHistoryFrames.
Print Assumptions ArithmeticGuardedJointHistoryFrames.zero.
