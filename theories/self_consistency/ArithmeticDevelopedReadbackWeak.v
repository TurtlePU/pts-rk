(** A surviving weak contraction keeps its actual certificate. Erasing it
    drops a conversion constructor. Both cases are paid by the source read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts
 ArithmeticNormalizedProgram ArithmeticReadbackConstructors ArithmeticWeakReadbackConstructors ArithmeticBinaryConstructors ArithmeticStructuralCallBounds
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackInduction ArithmeticDevelopedReadbackRows ArithmeticDevelopedReadbackNodes
 ArithmeticDevelopedReadbackStructure ArithmeticFusedSymbolicHeadResidual ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations
 ArithmeticFusedSymbolicDevelopedHead ArithmeticSuperdevelopmentBinder ArithmeticWeakTargetModelRecovery ArithmeticRelativeModelCarrier ArithmeticAdditionOrder
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticArgumentPruning ArithmeticAdditionCancellation.
Module ArithmeticDevelopedReadbackWeak.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticDevelopedReadback.ArithmeticDevelopedReadback
 ArithmeticDevelopedReadbackRows.ArithmeticDevelopedReadbackRows ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation wk:=ArithmeticWeakTargetModelRecovery.weak.
Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action.
Definition promote G p n t c u (M:models G p)
 (src:derives G(input p true n t(unary CVar c)u))(tail:row G p false n t c u):row G p true n t(unary CVar c)u.
Proof.
 intros J f y m ed;rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ src) as r;rewrite input_ren,ArithmeticArgumentPruning.unary_rename in r.
 eapply open_result;[exact (tail J f y m ed)|];intros K g e h fee got;rewrite result_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (h _ r) as r1;rewrite input_ren,ArithmeticArgumentPruning.unary_rename in r1.
 pose proof (h _ ed) as ed1;unfold edge in ed1;rewrite ArithmeticSuperdevelopmentBinder.observed_rename in ed1.
 pose (M1:=move_models _ _ _ _ h (move_models _ _ _ _ m M)).
 assert (price:derives K(Le (unary CVar e)(unary CVar (rn g(rn f c))))) by (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|exact fee]).
 apply (pack K _ _ _ _ _ _ (unary CVar e)price).
 eapply ArithmeticReadbackConstructors.atomic;[exact (target_normal M1)|exact got|exact (charge _ _ _ _ _ _ _ _ _ M1 r1 ed1 price)].
Defined.
Definition surviving G p n t w c u x y (M:models G p)
 (src:derives G(input p true n t(binary CConversion w c)u))(whole:derives G(step p n t x))
 (weak:derives G(action p n x w y))(tail:derives G(result p true n y c u)):
 derives G(result p true n x (binary CConversion w c)u).
Proof.
 eapply open_result;[exact tail|];intros J f e m fee got;rewrite result_ren,binary_rename.
 pose (K:=move_models _ _ _ _ m M);pose proof (m _ src) as r;rewrite input_ren,binary_rename in r.
 pose proof (m _ whole) as ed;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in ed.
 pose proof (m _ weak) as wk1;unfold action in wk1;rewrite ArithmeticWeakTargetModelRecovery.weak_rename in wk1.
 assert (w0:derives J(wk ((ren f p)12)((ren f p)13)(rn f n)(rn f x)(rn f w)(rn f y))).
 { pose proof (store K) as store0.
   exact (ArithmeticRelativeModelCarrier.two_model_fact J _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.WeakTarget _
    (residual_range _ _ K)(residual_width _ _ K)(and_left _ _ _ store0)(target_raw K)
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store0)))(target_normal K)wk1). }
 pose (price:=ArithmeticDevelopedReadbackNodes.binary_mono J CConversion (rn f w)(rn f c)(rn f w)e (reflexive _ _) fee).
 apply (pack J _ _ _ _ _ _ (binary CConversion (rn f w)e) price).
 exact (ArithmeticWeakReadbackConstructors.expand J _ _ _ _ _ _ _ e _ _ (target_normal K) w0 got
    (charge _ _ _ _ _ _ _ _ _ K r (or_right _ _ _ ed)price)).
Defined.
Definition weak_fields G p n t w s i (v:derives G(wk(p 8)(p 9)n t w s)):
 derives G(Le (nth i [n;t;w;s] Zero)(p 8)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ i v). Defined.
Definition expand G p n t w s c u (M:models G p)(src:derives G(input p true n t(binary CConversion w c)u))
 (weak:derives G(wk(p 8)(p 9)n t w s))(tail:row G p true n s c u):row G p true n t(binary CConversion w c)u.
Proof.
 apply (ArithmeticDevelopedReadbackStructure.any _ _ _ _ _ _ _ M src);intros J f x m dev;rewrite binary_rename.
 pose (q:=ren f p);pose (K:=move_models _ _ _ _ m M).
 pose proof (m _ weak) as weak0;rewrite ArithmeticWeakTargetModelRecovery.weak_rename in weak0.
 pose proof (m _ src) as r;rewrite input_ren,binary_rename in r.
 assert (split0:derives J(ArithmeticFusedSymbolicHeadResidual.result q (rn f n)(rn f w)(rn f s)x)).
 { eapply (ArithmeticFusedSymbolicDevelopedHead.single J (Add(q 8)(q 8))(q 6)(q 7)(q 8)(q 9)q _ _ _ _ _ (source_raw K)(source_normal K)(store K));
   [apply ArithmeticAdditionOrder.monotone;[exact (weak_fields J q _ _ _ _ 0 weak0)|exact (weak_fields J q _ _ _ _ 1 weak0)]|
    apply ArithmeticAdditionOrder.monotone;[exact (weak_fields J q _ _ _ _ 0 weak0)|exact (weak_fields J q _ _ _ _ 3 weak0)]|
    eapply transitive;[exact (weak_fields J q _ _ _ _ 2 weak0)|apply ArithmeticAdditionCancellation.extend_right]|exact weak0|exact dev]. }
 pose (t0:=moved_row _ _ _ _ _ _ _ _ _ m tail).
 eapply (ArithmeticFusedSymbolicHeadResidual.cases J q (rn f n)(rn f w)(rn f s)x _ split0).
 - intros D g h ed;rewrite result_ren,binary_rename.
   eapply open_result;[exact (t0 D g (rn g x)h (or_right _ _ _ ed))|];intros F a e more fee re;rewrite result_ren,binary_rename.
   eapply pack;[|exact re].
   eapply transitive;[exact fee|apply ArithmeticCallBounds.forget_successor,second_bound].
 - intros D g y h we de;rewrite result_ren,binary_rename.
   pose proof (h _ r) as r1;rewrite input_ren,binary_rename in r1;pose proof (h _ dev) as dev1;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren in dev1.
   eapply surviving;[exact (move_models _ _ _ _ h K)|exact r1|exact dev1|exact we|exact (t0 D g y h (or_right _ _ _ de))].
Defined.
End ArithmeticDevelopedReadbackWeak.
Print Assumptions ArithmeticDevelopedReadbackWeak.expand.
