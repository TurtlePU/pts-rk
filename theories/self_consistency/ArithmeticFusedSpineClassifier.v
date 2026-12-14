(** The actual output classifier on a positive application spine retains
    its low sort. The same finite frame computes its formation judgment
    without a new observer or an assumption about the caller's next use. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticTypedSingleOperations ArithmeticTypedDestinationCarriers
 ArithmeticTypedSourceSubstitutionExposure ArithmeticTypingContext ArithmeticNormalizedFacts ArithmeticJointEnvironment ArithmeticFusedDataEnvironment ArithmeticFusedWorkerRow
 ArithmeticFusedWorkerStep ArithmeticFusedBetaReset ArithmeticStructuralCallBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroObserved ArithmeticFusedRankOneBeta
 ArithmeticFusedReturnedReset ArithmeticFusedReturnedClassifier ArithmeticFusedReturnedOrigin ArithmeticFusedReturnedFrameChoice ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedBinderAssembly ArithmeticJointStructuralCases ArithmeticFusedSpineCertificate ArithmeticFusedSpineProgress.
Module ArithmeticFusedSpineClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedRankOneBeta.ArithmeticFusedRankOneBeta.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation born:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation fact N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) op xs).
Local Abbreviation sf J n u Z V:=(fact J SubstituteForm [Zero;Zero;n;Z;u;V]).
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation limit:=ArithmeticFusedDataEnvironment.limit.
Local Abbreviation prev:=ArithmeticFusedSpineCertificate.state.
Local Abbreviation given:=ArithmeticFusedSpineCertificate.point.
Local Abbreviation one:=(Succ Zero).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition source_cover G O K J k C n D m L e (H:derives G (ArithmeticFusedReturnedFrameChoice.input O K J k C n D m L e)):derives G (Le (syntax_bound O)(syntax_bound J)).
Proof. eapply ArithmeticFusedReturnedFrameChoice.choose;[exact H|].
 intros Q f mv S w Root F obs;eapply transitive;[exact (ArithmeticFusedReturnedOrigin.models F ArithmeticFusedZeroFrameLeaves.source_syntax)|get obs].
Qed.
Definition concrete G O K J n D A t X Z u I b j V (MO:derives G (conditions O)) (MK:derives G (conditions K)) (MJ:derives G (conditions J))
 (Pay:derives G (R.room O K J n D A t X Z u)) (WF:derives G (wf K n D))
 (TZ:derives G (typing O (Succ n)(ext D X) Z (sort b))) (NZ:derives G (nf O (Succ n) Z)) (NB:derives G (grd O b j)) (Rank:derives G (Le j one))
 (BE:derives G (Le (ext I u)(R.maximum_env n u))) (PU:derives G (fact K Push [Zero;n;u;ext I u]))
 (EG:derives G (env O K K (limit n D X u) Zero (Succ n)(ext D X) n D (ext I u))) (S:derives G (sf J n u Z V)):derives G (classified J one n D V).
Proof.
 pose proof (and_left _ _ _ Pay) as fs;pose proof (and_left _ _ _ (and_right _ _ _ Pay)) as fw;pose proof (and_right _ _ _ (and_right _ _ _ Pay)) as fn.
 assert (old:derives G (ArithmeticFusedZeroObserved.room O K J (Succ n)(ext D X) n D (R.maximum_env n u)(limit n D X u))).
 { apply and_intro;[eapply transitive;[|exact fw]|apply and_intro;[eapply transitive;[|exact fs]|eapply transitive;[|exact fn]]];unfold R.expense;ArithmeticFusedZeroSelection.pick. }
 pose proof (ArithmeticFusedZeroObserved.within G O K J (Succ n)(ext D X) n D (R.maximum_env n u)(limit n D X u)(ext I u) Z (sort b)
 MO MK MJ BE old WF TZ NZ EG) as sorted.
 assert (iJ:derives G (fact J Identity [n;I])) by (eapply (ArithmeticTypedDestinationCarriers.worker G K J Identity);[exact MK|exact MJ|
 eapply transitive;[|exact fs];unfold R.expense;ArithmeticFusedZeroSelection.pick|eapply transitive;[|exact fw];unfold R.expense;ArithmeticFusedZeroSelection.pick|
 exact (ArithmeticFusedReturnedReset.identity _ _ _ _ _ MK PU)]).
 pose proof (ArithmeticTypedSourceSubstitutionExposure.replace G _ _ _ _ Zero n I u Z V (original_model _ _ MJ)(worker_model _ _ MJ) iJ S) as op.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ (Succ n)(ext D X) Z (sort b) (normal_model _ _ MO) TZ) as oldwf.
 assert (cover:derives G (Le (syntax_bound O)(syntax_bound J))) by (eapply (source_cover G O K J (Succ n)(ext D X) n D (R.maximum_env n u)(limit n D X u)(ext I u));repeat (apply and_intro;[first [assumption]|]);exact EG).
 eapply (ArithmeticTypedEnvironment.class_intro _ J one n D V b j);[exact (ArithmeticJointStructuralCases.original_fact _ O J Natural [b;j] MO MJ cover NB)|exact Rank|].
 exact (ArithmeticFusedReturnedClassifier.sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ MJ sorted op).
Qed.
Definition at_point G H J n D A t X Z u b j V (M:derives G (md H)) (MJ:derives G (conditions J))
 (Pay:derives G (R.room (born H)(dst H) J n D A t X Z u)) (F:derives G (given H n D A t X Z u b j))
 (S:derives G (sf J n u Z V)):derives G (classified J one n D V).
Proof.
 pose (O:=born H);pose (K:=dst H);pose proof (ArithmeticTypedSingleSetup.models G H M) as mh.
 pose proof (ArithmeticTypedLiftSetup.new_source_model _ _ mh) as mo;pose proof (ArithmeticTypedLiftSetup.new_target_model _ _ mh) as mk.
 pose proof (ArithmeticTypedSingleOperations.target_typing G H n D u X M ltac:(get F)) as targ.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n D u X (normal_model _ _ mk) targ) as wf0.
 pose proof (and_left _ _ _ F) as lower.
 assert (e:derives G (ArithmeticFusedBetaReset.result H Zero n D X u)) by (get lower).
 eapply ex_elim;[exact e|].
 match goal with |-derives ?J1 _=>assert (mv:forall T,derives G T->derives J1 (shift_formula T)) by (intros T T0;apply under,renaming;exact T0) end.
 unfold shift_formula;rewrite classified_rename.
 eapply (concrete _ (rename_parameters Datatypes.S O)(rename_parameters Datatypes.S K)(rename_parameters Datatypes.S J)
 (shift_term n)(shift_term D)(shift_term A)(shift_term t)(shift_term X)(shift_term Z)(shift_term u)(Var 0)(shift_term b)(shift_term j)(shift_term V)).
 - rewrite <-conditions_rename;exact (mv _ mo).
 - rewrite <-conditions_rename;exact (mv _ mk).
 - rewrite <-conditions_rename;exact (mv _ MJ).
 - rewrite <-R.room_ren;exact (mv _ Pay).
 - pose proof (mv _ wf0) as wf1;unfold shift_formula,ArithmeticNormalizedFacts.fact in wf1;rewrite ArithmeticCheckerFacts.fact_rename in wf1;exact wf1.
 - pose proof (mv _ (ltac:(get F):derives G (typing O (Succ n)(ext D X) Z (sort b)))) as z;unfold shift_formula in z;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in z;exact z.
 - pose proof (mv _ (ltac:(get F):derives G (nf O (Succ n) Z))) as z;unfold shift_formula in z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z.
 - pose proof (mv _ (ltac:(get F):derives G (grd O b j))) as z;unfold shift_formula,grd in z;rewrite ArithmeticCheckerFacts.fact_rename in z;exact z.
 - exact (mv _ (ltac:(get lower):derives G (Le j one))).
 - unfold R.maximum_env,binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left;eapply and_right;apply here|apply reflexive]].
 - eapply and_left;do 2 eapply and_right;apply here.
 - do 3 eapply and_right;apply here.
 - pose proof (mv _ S) as z;unfold shift_formula in z;rewrite ArithmeticHereditaryFacts.fact_rename in z;exact z.
Qed.
Theorem classified_output G H J n D A t X Z u V (M:derives G (md H)) (MJ:derives G (conditions J))
 (Pay:derives G (R.room (born H)(dst H) J n D A t X Z u)) (F:derives G (prev H n D A t X Z u)) (S:derives G (sf J n u Z V)):derives G (classified J one n D V).
Proof.
 eapply (eliminate 2 (syntax_bound (src H)));[|exact F];unfold raise;rewrite classified_rename.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (syntax_bound (src H)) G A0) end.
 eapply (at_point _ (ArithmeticTypedSingleSetup.up_parameters 2 H)(up_parameters 2 J) _ _ (up 2 A)(up 2 t)(up 2 X)(up 2 Z) _ (Var 1)(Var 0));
 [pose proof (mv _ M) as z;rewrite ArithmeticTypedSingleSetup.conditions_rename in z;exact z|
 pose proof (mv _ MJ) as z;rewrite conditions_rename in z;exact z|
 pose proof (mv _ Pay) as z;rewrite R.room_ren in z;exact z|apply here|pose proof (mv _ S) as z;rewrite ArithmeticHereditaryFacts.fact_rename in z;exact z].
Qed.
Definition graded H n D A t Z u x V:=And (ArithmeticFusedWorkerStep.value H Zero n D A t Z u x V) (classified H one n D V).
Definition output J n D A t Z u:=exists_block 2 (R.output n t Z u) (graded (up_parameters 2 J)(up 2 n)(up 2 D)(up 2 A)(up 2 t)(up 2 Z)(up 2 u)(Var 1)(Var 0)).
Theorem complete G H J n D A t X Z u (M:derives G (md H)) (MJ:derives G (conditions J)) (Pay:derives G (R.room (born H)(dst H) J n D A t X Z u))
 (F:derives G (prev H n D A t X Z u)):derives G (output J n D A t Z u).
Proof.
 pose (B:=R.output n t Z u);unfold output;eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact (ArithmeticFusedSpineProgress.complete _ _ _ _ _ _ _ _ _ _ M MJ Pay F)].
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G A0);pose proof (here ctx A0) as pt end.
 apply and_intro;[exact pt|eapply (classified_output _ (ArithmeticTypedSingleSetup.up_parameters 2 H)(up_parameters 2 J) _ _ (up 2 A)(up 2 t)(up 2 X)(up 2 Z) _ (Var 0))].
 - pose proof (mv _ M) as z;rewrite ArithmeticTypedSingleSetup.conditions_rename in z;exact z.
 - pose proof (mv _ MJ) as z;rewrite conditions_rename in z;exact z.
 - pose proof (mv _ Pay) as z;rewrite R.room_ren in z;exact z.
 - pose proof (mv _ F) as z;rewrite ArithmeticFusedSpineCertificate.state_ren in z;exact z.
 - get pt.
Qed.
End ArithmeticFusedSpineClassifier.
Print Assumptions ArithmeticFusedSpineClassifier.complete.
