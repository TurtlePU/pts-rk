(** A single actual greedy digit at a varying argument can be shared by
    every occurrence in an arbitrary raw substitution. All models used by
    the body induction are constructed after the input observers are known. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSuperdevelopment
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSquareEntry ArithmeticSuperdevelopmentSubstitutionSupplyBudget ArithmeticSuperdevelopmentSubstitutionSupplyFrame
 ArithmeticSuperdevelopmentSubstitutionSupply ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionActionModels
 ArithmeticSuperdevelopmentComparisonTables ArithmeticProjectedRawInput ArithmeticGuardedSubstitutionSweep ArithmeticParallelPassObservation ArithmeticFusedHigherSweepFunded
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroSelection ArithmeticFusedOuterComparison ArithmeticTermTowerBounds.
Module ArithmeticFusedHigherSweepSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation graph:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation width:=ArithmeticSuperdevelopmentSquareEntry.width. Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionSupply.limit.
Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields. Local Abbreviation slots:=ArithmeticSuperdevelopmentSubstitutionSupplyFrame.slots.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac send step h rule:=let v:=fresh in pose proof (step _ h) as v;rewrite rule in v;exact v.
Definition at_tables G W R H T N l r L n t x y a b z w (mr:derives G (model W R (Succ W)))(mh:derives G (graph W R (Succ W)H))(mt:derives G (model W T (Succ W)))
 (paid:derives G (Le (limit L) W))(Box:fields G L [b;a;y;x;t;t;n])(st:derives G (fact T (Succ W) Scope [Succ n;t]))(sx:derives G (fact T (Succ W) Scope [n;x]))
 (edge:derives G (pass W H n x y))(A:derives G (raw W R t x a))(B:derives G (raw W R t y b))
 (mn:derives G (conditions N))(nn:derives G (nf N n y))(ml:derives G (frame l))(mq:derives G (frame r))(oa:derives G (obs l n a z))(ob:derives G (obs r n b w)):derives G (Eq z w).
Proof.
 eapply (ArithmeticSuperdevelopmentSubstitutionSupply.choose G (width L) W 6 _ ltac:(lia));intros J f q move tables.
 pose (W0:=rn f W);pose (c:=width (rn f L));pose (P:=slots c W0 (rn f T) W0 (rn f R) W0 (rn f H)q).
 pose proof (move _ paid) as pay;cbn [rename_formula] in pay;rewrite ArithmeticSuperdevelopmentSubstitutionSupply.limit_rename in pay.
 pose proof (move _ mt) as mt0;rewrite model_rename in mt0;pose proof (move _ mr) as mr0;rewrite model_rename in mr0;pose proof (move _ mh) as mh0;rewrite ArithmeticSuperdevelopment.model_rename in mh0.
 pose (F:=ArithmeticSuperdevelopmentSubstitutionSupplyFrame.frame J c W0 (rn f T)W0 (rn f R)W0 (rn f H)q mt0 mr0 mh0 pay pay pay tables).
 cbn [rename_formula];eapply (ArithmeticFusedHigherSweepFunded.observe J P (ren f l)(ren f r)(rename_parameters f N)(rn f L)(rn f n)(rn f t)(rn f x)(rn f y)(rn f a)(rn f b)(rn f z)(rn f w));[exact F| | | | | | | | | | | | ].
 - apply and_intro;[apply reflexive|exact (ArithmeticSuperdevelopmentSubstitutionSupplyFrame.entry_bounds J c W0 W0 pay pay)].
 - intros i ib;destruct i as [|[|[|[|[|[|[|i]]]]]]];try (cbn in ib;lia);first [exact (move _ (Box 0 ltac:(cbn;lia)))|exact (move _ (Box 1 ltac:(cbn;lia)))|exact (move _ (Box 2 ltac:(cbn;lia)))|exact (move _ (Box 3 ltac:(cbn;lia)))|exact (move _ (Box 4 ltac:(cbn;lia)))|exact (move _ (Box 5 ltac:(cbn;lia)))|exact (move _ (Box 6 ltac:(cbn;lia)))].
 - apply and_intro;[send move st fact_rename|send move sx fact_rename].
 - send move edge ArithmeticWorkerBodyParallelProgram.pass_rename.
 - send move A ArithmeticGuardedSubstitutionSweep.raw_ren.
 - send move B ArithmeticGuardedSubstitutionSweep.raw_ren.
 - send move mn conditions_rename.
 - send move nn ArithmeticHereditaryNormalSyntax.normal_rename.
 - send move ml frame_rename.
 - send move mq frame_rename.
 - send move oa obs_rename.
 - send move ob obs_rename.
Defined.
Theorem agree G N s p q W0 R0 W1 R1 n t x y a b z w (mn:derives G (conditions N))(sm:derives G (frame s))(mp:derives G (frame p))(mq:derives G (frame q))
 (m0:derives G (model W0 R0 (Succ W0)))(m1:derives G (model W1 R1 (Succ W1)))
 (st:sc G (Succ n)t)(sx:sc G n x)(edge:derives G (actual s n x y))(ny:derives G (nf N n y))
 (s0:derives G (raw W0 R0 t x a))(s1:derives G (raw W1 R1 t y b))(oa:derives G (obs p n a z))(ob:derives G (obs q n b w)):derives G (Eq z w).
Proof.
 destruct st as [B [T [MB st]]],sx as [A [S [MA sx]]];pose (xs:=[b;a;y;x;t;t;n]);pose (L:=sum xs).
 pose (aux:=[W0;W1;s 0;s 2;B;A;limit L]);pose (W:=sum aux).
 eapply (ArithmeticSuperdevelopmentComparisonTables.tables G W W);intros K f R H F move mr mh mt.
 assert (pay:forall t,ArithmeticFusedZeroSelection.position t aux->derives K (Le (rn f t)(rn f W))) by (intros v inside;exact (move _ (ArithmeticFusedZeroSelection.component G aux v inside))).
 Local Ltac member xs:=unfold xs;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 cbn [rename_formula];eapply (at_tables K (rn f W)R H F (rename_parameters f N)(ren f p)(ren f q)(rn f L)(rn f n)(rn f t)(rn f x)(rn f y)(rn f a)(rn f b)(rn f z)(rn f w) mr mh mt).
 - rewrite <-ArithmeticSuperdevelopmentSubstitutionSupply.limit_rename;apply pay;member aux.
 - intros j bound;destruct j as [|[|[|[|[|[|[|j]]]]]]];cbn [nth] in *;try (cbn in bound;lia).
   all:match goal with |-derives _ (Le (rn ?g ?v) _)=>apply (move (Le v L));unfold L,xs;ArithmeticFusedZeroSelection.pick end.
 - eapply (ArithmeticModelCarrier.original_fact K (rn f B) (rn f W));[apply pay;member aux|send move MB model_rename|exact mt|send move st fact_rename].
 - eapply (ArithmeticModelCarrier.original_fact K (rn f A) (rn f W));[apply pay;member aux|send move MA model_rename|exact mt|send move sx fact_rename].
 - eapply (ArithmeticGuardedSubstitutionSweep.promote K (ren f s));[send move sm frame_rename|exact mr|exact mh|apply pay;member aux|apply pay;member aux|send move edge actual_rename].
 - eapply (ArithmeticModelCarrier.original_fact K (rn f W0) (rn f W));[apply pay;member aux|send move m0 model_rename|exact mr|send move s0 ArithmeticGuardedSubstitutionSweep.raw_ren].
 - eapply (ArithmeticModelCarrier.original_fact K (rn f W1) (rn f W));[apply pay;member aux|send move m1 model_rename|exact mr|send move s1 ArithmeticGuardedSubstitutionSweep.raw_ren].
 - send move mn conditions_rename.
 - send move ny ArithmeticHereditaryNormalSyntax.normal_rename.
 - send move mp frame_rename.
 - send move mq frame_rename.
 - send move oa obs_rename.
 - send move ob obs_rename.
Qed.
End ArithmeticFusedHigherSweepSubstitution.
Print Assumptions ArithmeticFusedHigherSweepSubstitution.agree.
