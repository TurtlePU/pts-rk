(** Read the original outer-variable substitution and the cancellation of
    its classifier against the same two residual histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFormulaActions
 ArithmeticArgumentPruning ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses ArithmeticSubstitutionVariableValues ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSelectedSubstitutionLeaves ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticModelCarrier ArithmeticFactTransport ArithmeticRetainedVariableLookup
 ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedVariableClassifier ArithmeticTypedSourceTransfer ArithmeticTypingContext ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram
 ArithmeticCallBounds ArithmeticVariableEndpointTyping ArithmeticSourceTypedEndpoint ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticTypedSourceLeafPackets ArithmeticNormalizedFacts ArithmeticBinaryConstructors.
Module ArithmeticOuterVariableEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation result:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation rn:=rename_term.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation nf:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Opaque iterate.
Local Ltac carry m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition above_cross G B R W T a b i x y (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (N:derives G (fact R (Succ B) Natural [a;Succ i])) (P:derives G (fact R (Succ B) Natural [b;i]))
 (H:derives G (fact T (Succ W) Substitute [Zero;x;var a;y])):derives G (Eq y (var b)).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (Add B W) (Succ(Add B W)))|].
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticSourceModelWitnesses.under_binder G A) as m;pose proof (and_right _ _ _ (here K A)) as big end.
 cbn [shift_formula rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 eapply (ArithmeticSubstitutionVariableValues.above_value _ _ (Var 0) Zero (rn S x)(rn S a)(rn S i));[exact big| | |apply zero|].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|carry m MR model_rename|exact big|carry m N fact_rename].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|carry m MR model_rename|exact big|carry m P fact_rename].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticDigitBounds.extend_left|carry m MT model_rename|exact big|].
   pose proof (m _ H) as h;rewrite fact_rename in h;cbn [map rename_term] in h;rewrite ArithmeticArgumentPruning.unary_rename in h;exact h.
Qed.
Definition pinned G P q n t a b i x L r u (M:derives G (conditions P)) (F:derives G (frame q)) (E:derives G (Eq t (var a)))
 (N:derives G (raw P Natural [a;Succ i])) (P0:derives G (raw P Natural [b;i])) (NV:derives G (norm P n (var b)))
 (H:derives G (next q n t x L r u)):derives G (Eq u (var b)).
Proof.
 eapply ArithmeticSelectedSubstitutionLeaves.pinned;[exact M|exact F|exact NV|exact H|];intros J f y m h;rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticArgumentPruning.unary_rename in ee.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ F) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 eapply above_cross;[exact (original_model _ _ mm)|exact (and_left _ _ _ fr)|carry m N fact_rename|carry m P0 fact_rename|].
 eapply ArithmeticFactTransport.transport;[|exact h];fields.
Qed.
Definition assemble G P q n D t a b i x L K r u z U C g (M:derives G (conditions P)) (F:derives G (frame q)) (E:derives G (Eq t (var a)))
 (N:derives G (raw P Natural [a;Succ i])) (P0:derives G (raw P Natural [b;i])) (N0:derives G (norm P n U))
 (VC:derives G (And (typing P n D (var b) U) (norm P n (var b)))) (UC:derives G (typing P n D U (srt g)))
 (S0:derives G (raw P Shift [Zero;U;C])) (H:derives G (next q n t x L r u)) (Hc:derives G (next q n C x K r z)):derives G (result P n D u z g).
Proof.
 pose proof (symmetry _ _ _ (pinned _ _ _ _ _ _ _ _ _ _ _ _ M F E N P0 (and_right _ _ _ VC) H)) as e1.
 pose proof (symmetry _ _ _ (ArithmeticSelectedSubstitutionLeaves.weakened _ _ _ _ _ _ _ _ _ _ M F N0 S0 Hc)) as e2.
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;[|eapply and_left;exact VC| |eapply and_right;exact VC| |exact UC| |exact N0];fields.
Qed.
Theorem at_declaration G P Q q W n D A U C x t a av h hv b v i j k r u z (M:derives G (conditions P)) (MQ:derives G (conditions Q))
 (I:derives G (inc P Q)) (F:derives G (frame q)) (RW:derives G (Le (normal_bound P) W))
 (BS:derives G (Le (iterate 384 W)(syntax_bound Q))) (BN:derives G (Le (iterate 384 W)(normal_bound Q)))
 (TA:derives G (typing P n D A (srt a))) (NA:derives G (norm P n A)) (AV:derives G (raw P Natural [a;av]))
 (LU:derives G (lookup P D i U)) (NU:derives G (norm P n U)) (SU:derives G (sorted P n D U h hv))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (T:derives G (typing P (Succ n)(ext D A) t C))
 (E:derives G (Eq t (var v))) (NV:derives G (raw P Natural [v;Succ i]))
 (H:derives G (next q n t x j r u)) (HC:derives G (next q n C x k r z)):derives G (result Q n D u z b).
Proof.
 assert (vt:derives G (typing P (Succ n)(ext D A)(var v) C)) by (eapply ArithmeticFactTransport.transport;[|exact T];fields).
 pose proof (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ M NV vt) as lo.
 pose proof (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ lo)) as range.
 pose proof (ArithmeticRetainedVariableLookup.shift _ _ _ D A i U C (original_model _ _ M) LU (and_right _ _ _ lo)) as sh.
 pose proof (ArithmeticRetainedVariableLookup.grade _ _ n D A U C a av h hv b M TA NA AV (and_left _ _ _ SU)(and_right _ _ _ SU) TC sh) as gr.
 assert (uc:derives G (typing P n D U (srt b))) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact SU];fields).
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I uc) as uq.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ I NU) as un.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ I sh) as sq.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I NV) as nvq.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ I LU) as luq.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Wf _ I (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ M) TA)) as wfq.
 assert (nn:derives G (Le n W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;U;srt b] 0 uc)|exact RW]).
 assert (dd:derives G (Le D W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;U;srt b] 1 uc)|exact RW]).
 assert (uu:derives G (Le U W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;U;srt b] 2 uc)|exact RW]).
 eapply (ArithmeticVariableEndpointTyping.select G Q i W);[exact MQ|eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact range|exact nn]|
 eapply transitive;[apply (height_monotone 128 384);lia|exact BS]|].
 intros J f code m nc bc;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof (m _ MQ) as mq;rewrite conditions_rename in mq.
 assert (bound:derives J (Le (ArithmeticVariableEndpointTyping.cost (rn f n)(rn f D) code (rn f U))(iterate 384 (rn f W)))).
 { change 384 with (256+128);rewrite iterate_add;eapply ArithmeticVariableEndpointTyping.room;[| |exact bc|].
 all:eapply transitive;[first [exact (m _ nn)|exact (m _ dd)|exact (m _ uu)]|apply increasing]. }
 pose proof (m _ BS) as bs;cbn [rename_formula] in bs;rewrite iterate_rename in bs.
 pose proof (m _ BN) as bn;cbn [rename_formula] in bn;rewrite iterate_rename in bn.
 assert (vc:derives J (And (typing (rename_parameters f Q) (rn f n)(rn f D)(var code)(rn f U)) (norm (rename_parameters f Q)(rn f n)(var code)))).
 { eapply ArithmeticVariableEndpointTyping.at_code;[exact mq|carry m wfq ArithmeticNormalizedFacts.fact_rename|exact nc|carry m luq fact_rename|exact (m _ range)|exact bound|exact bs|exact bn]. }
 eapply (assemble J (rename_parameters f Q)(ArithmeticParallelPassObservation.ren f q) (rn f n)(rn f D)(rn f t)(rn f v) code (rn f i)(rn f x)(rn f j)(rn f k)(rn f r)(rn f u)(rn f z)(rn f U)(rn f C)(rn f b)).
 all:first [exact mq|exact nc|exact vc|carry m F ArithmeticParallelPassObservation.frame_rename|let y:=fresh in pose proof (m _ E) as y;cbn [rename_formula] in y;rewrite ArithmeticArgumentPruning.unary_rename in y;exact y
 |carry m nvq fact_rename|carry m un ArithmeticNormalizedFacts.fact_rename|let y:=fresh in pose proof (m _ uq) as y;rewrite ArithmeticNormalizedFacts.fact_rename in y;cbn [map] in y;rewrite ArithmeticArgumentPruning.unary_rename in y;exact y
 |carry m sq fact_rename|carry m H ArithmeticTypedSourceParallelContractum.next_rename|carry m HC ArithmeticTypedSourceParallelContractum.next_rename].
Qed.
End ArithmeticOuterVariableEndpoint.
Print Assumptions ArithmeticOuterVariableEndpoint.at_declaration.
