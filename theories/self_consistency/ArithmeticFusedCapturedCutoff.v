(** Shifting f x beneath its newest declaration leaves x at index zero.
    No top insertion, of any amount, produces that same application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNumericConstructors ArithmeticNaturalFunctionality ArithmeticIndexOffset ArithmeticOffsetShiftProgram
 ArithmeticOffsetShiftConstructors ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftIndexView
 ArithmeticOffsetShiftIndexSyntax ArithmeticScopeConstructors ArithmeticFusedZeroSelection
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOperations ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetScopedFunctionality
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertions
 ArithmeticAdditionCancellation ArithmeticFixedOriginInterpretation ArithmeticFusedFutureInsertionEnvelope
 ArithmeticContextConstructors ArithmeticNormalConstructors ArithmeticAuxiliaryTypingConstructors
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetCarrier ArithmeticOffsetContextData
 ArithmeticFiniteSetActions ArithmeticBoundedBlockMapping ArithmeticCallSyntax ArithmeticFusedFutureAnchor ArithmeticFusedLookupRecovery ArithmeticFusedGradedPaths
 ArithmeticFusedBinderAllowance.
Module ArithmeticFusedCapturedCutoff.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation one := (Succ Zero).
Local Abbreviation two := (Succ one).
Local Abbreviation var := (unary StructuralCodes.TVar).
Local Abbreviation app := (binary StructuralCodes.TApp).
Local Abbreviation v0 := (var (nc 0)).
Local Abbreviation v1 := (var (nc 1)).
Local Abbreviation v2 := (var (nc 2)).
Definition subject := app v1 v0.
Definition image := app v2 v0.
Local Abbreviation shift := ArithmeticOffsetShiftProgram.fact.
Local Abbreviation query := ArithmeticOffsetShiftProgram.query.
Local Abbreviation natf R W a i := (fact R (Succ W) Natural [a;i]).
Local Abbreviation sm := ArithmeticOffsetShiftProgram.model.
Local Abbreviation off := ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation rn := rename_term.
Local Abbreviation sum := ArithmeticFusedZeroSelection.sum.
Local Abbreviation core := ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation srcb := ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation src := ArithmeticTypingOffsetParameters.src_original.
Local Abbreviation offsetb := ArithmeticTypingOffsetParameters.offset_bound.
Local Abbreviation osrc P := (ArithmeticOffsetSubstitutionSetup.offset_syntax (ArithmeticTypingOffsetParameters.substitutions P)).
Local Abbreviation dst := ArithmeticTypingOffsetParameters.offset_table.
Local Abbreviation shift_model := ArithmeticTypingOffsetOperations.offset_model.
Local Abbreviation original_model := ArithmeticTypingOffsetOperations.offset_original.
Local Abbreviation W := ArithmeticFusedFutureGuardedWorld.parameters.

(** A closed arithmetic capacity, independent of all table choices. *)
Definition capacity := sum [invoke Natural [nc 0;Zero];invoke Positive [nc 1;one];invoke Natural [nc 1;one];
 invoke Positive [nc 2;Add one one];invoke Natural [nc 2;Add one one];
 invoke Scope [two;v0];invoke Scope [two;v1];invoke Scope [two;subject];
 query one one v0 v0;query one one v1 v2;query one one subject image].
Local Ltac paid h := eapply transitive with (t:=capacity);[unfold capacity;ArithmeticFusedZeroSelection.pick|exact h].
Local Ltac field h := first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].

Definition grade_rows G W R (m:derives G (model W R (Succ W))) (room:derives G (Le capacity W)):
 derives G (And (natf R W (nc 0) Zero) (And (natf R W (nc 1) one) (natf R W (nc 2) (Add one one)))).
Proof.
 assert (p:derives G (fact R (Succ W) Positive [nc 1;one])) by (apply ArithmeticNumericConstructors.one;[exact m|paid room]).
 apply and_intro;[apply ArithmeticNumericConstructors.zero;[exact m|paid room]|apply and_intro].
 - apply ArithmeticNumericConstructors.from_positive;[exact m|exact p|paid room].
 - apply ArithmeticNumericConstructors.from_positive;[exact m| |paid room].
   eapply (ArithmeticNumericConstructors.digit _ false _ _ _ one);[exact m|exact p|paid room].
Defined.

Definition ground_shift G W R T (m:derives G (model W R (Succ W))) (sh:derives G (sm W R (Succ W) T (Succ W)))
 (room:derives G (Le capacity W)):derives G (shift T (Succ W) one one subject image).
Proof.
 pose proof (grade_rows _ _ _ m room) as nums.
 eapply (ArithmeticOffsetShiftConstructors.node _ AppNode);[exact sh| | |paid room].
 - eapply (ArithmeticOffsetShiftConstructors.above _ W _ _ _ _ _ _ one);
     [exact sh|apply reflexive|field nums|field nums|apply reflexive|paid room].
 - eapply (ArithmeticOffsetShiftConstructors.copy _ true W _ _ _ _ _ _ Zero);
     [exact sh|apply reflexive|field nums|apply reflexive|paid room].
Defined.

Definition ground_scope G W R (m:derives G (model W R (Succ W))) (room:derives G (Le capacity W)):
 derives G (fact R (Succ W) Scope [two;subject]).
Proof.
 pose proof (grade_rows _ _ _ m room) as nums.
 eapply (ArithmeticScopeConstructors.node _ AppNode);[exact m| | |paid room].
 - eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ one);[exact m|field nums|apply reflexive|paid room].
 - eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ Zero);[exact m|field nums|apply successor_right,reflexive|paid room].
Defined.

(** Recover the results at both literal children of an arbitrary application row. *)
Definition children G W R T k d a b x y (sh:derives G (sm W R (Succ W) T (Succ W)))
 (run:derives G (shift T (Succ W) k d (app a b) (app x y))):
 derives G (And (shift T (Succ W) k d a x) (shift T (Succ W) k d b y)).
Proof.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G AppNode _ _ _ _ k d a b (app x y) sh run) as seen.
 eapply (eliminate 2 W);[|exact seen].
 unfold raise;match goal with |-derives ?J _=>change (derives J (And (rename_formula (fun i=>2+i) (fact T (Succ W) Shift [k;d;a;x]))
   (rename_formula (fun i=>2+i) (fact T (Succ W) Shift [k;d;b;y])))) end.
 rewrite !fact_rename;cbn [map rename_term].
 match goal with |-derives (?p::?J) _=>pose proof (here J p) as both end.
 pose proof (and_left _ _ _ both) as shape.
 unfold up in shape;rewrite binary_rename in shape.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ shape) as pair.
 apply and_intro.
 - eapply (ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ (Var 1));[apply eq_reflexivity|apply eq_reflexivity|
    apply eq_reflexivity|apply symmetry;exact (ArithmeticPairDeductions.first _ _ _ _ _ pair)|exact (and_left _ _ _ (and_right _ _ _ both))].
 - eapply (ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ (Var 0));[apply eq_reflexivity|apply eq_reflexivity|
    apply eq_reflexivity|apply symmetry;exact (ArithmeticPairDeductions.second _ _ _ _ _ pair)|exact (and_right _ _ _ (and_right _ _ _ both))].
Defined.

Definition top_index G W R T d a i b j (m:derives G (model W R (Succ W))) (sh:derives G (sm W R (Succ W) T (Succ W)))
 (na:derives G (natf R W a i)) (nb:derives G (natf R W b j)) (run:derives G (shift T (Succ W) Zero d (var a) (var b))):
 derives G (Eq j (Add i d)).
Proof.
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G W R T Zero d a i (var b) m sh na run) as seen.
 pose proof (push 2 W G _ nb) as nn;unfold raise in nn;rewrite fact_rename in nn;cbn [map rename_term] in nn.
 pose proof (push 2 W G _ m) as mm;unfold raise in mm;rewrite model_rename in mm.
 eapply (eliminate 2 W);[|exact seen]. unfold raise;cbn [rename_formula rename_term].
 match goal with |-derives (?p::?J) _=>pose proof (here J p) as row end.
 pose proof (and_left _ _ _ row) as output;unfold up in output;rewrite ArithmeticArgumentPruning.unary_rename in output.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ output) as eb.
 eapply ArithmeticEquality.transitivity;[|eapply ArithmeticIndexOffset.above_value;[apply zero|field row]].
 eapply ArithmeticNaturalFunctionality.natural_unique;[apply under;exact mm|apply under;exact nn|].
 eapply ArithmeticCheckerFacts.two_equal;[apply symmetry;exact eb|apply eq_reflexivity|field row].
Defined.

Definition no_prefix G W R T d (m:derives G (model W R (Succ W))) (sh:derives G (sm W R (Succ W) T (Succ W)))
 (room:derives G (Le capacity W)):derives G (Not (shift T (Succ W) Zero d subject image)).
Proof.
 pose proof (grade_rows _ _ _ m room) as nums.
 apply imp_intro. match goal with |-derives (?p::?J) _=>pose proof (children _ _ _ _ _ _ v1 v0 v2 v0 (under _ _ _ sh) (here J p)) as pair end.
 pose proof (top_index _ W R T d _ one _ (Add one one) (under _ _ _ m) (under _ _ _ sh)
   (under _ _ _ (and_left _ _ _ (and_right _ _ _ nums))) (under _ _ _ (and_right _ _ _ (and_right _ _ _ nums)))
   (and_left _ _ _ pair)) as moved.
 pose proof (top_index _ W R T d _ Zero _ Zero (under _ _ _ m) (under _ _ _ sh)
   (under _ _ _ (and_left _ _ _ nums)) (under _ _ _ (and_left _ _ _ nums)) (and_right _ _ _ pair)) as kept.
 assert (ed:derives _ (Eq Zero d)) by
   (eapply ArithmeticEquality.transitivity;[exact kept|apply ArithmeticAdditionOrder.left_zero]).
 match goal with |-derives ?J _=>assert (conflict:derives J (Eq (Succ (Add one Zero)) (Add one Zero))) end.
 { eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_successor|].
   eapply ArithmeticEquality.transitivity;[exact moved|apply addition;[apply eq_reflexivity|apply symmetry;exact ed]]. }
 eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply imp_elim;[apply arithmetic,successor_injective|].
 eapply ArithmeticEquality.transitivity;[apply successor,symmetry;apply arithmetic,addition_zero|].
 eapply ArithmeticEquality.transitivity;[exact conflict|apply arithmetic,addition_zero].
Defined.
Local Abbreviation s0 := (unary StructuralCodes.TSort (nc 0)).
Local Abbreviation ext X := (binary StructuralCodes.GExtend X s0).
Local Abbreviation aux := ArithmeticTypingOffsetParameters.src_aux.
Local Abbreviation scb := ArithmeticTypingOffsetParameters.scope_bound.
Local Abbreviation sct := ArithmeticTypingOffsetParameters.scope_table.
Local Abbreviation cb := ArithmeticTypingOffsetParameters.context_bound.
Local Abbreviation act := ArithmeticTypingOffsetParameters.amount.
Local Abbreviation reamount := ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation qn := ArithmeticNormalizedProgram.query.
Local Abbreviation wf := ArithmeticNormalizedProgram.Wf.
Local Abbreviation nf := ArithmeticNormalizedProgram.Normal.
Local Abbreviation an := ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation ty := ArithmeticNormalizedProgram.Typing.
Local Abbreviation normalized T W op xs := (ArithmeticNormalizedFacts.fact T (Succ W) op xs).
Definition seed E := invoke Context [Add two one;ext E].
Definition frame_capacity D E := sum [capacity;E;ext E;one;query Zero one s0 s0;query one one s0 s0;
 invoke Scope [one;s0];qn an [one;s0];qn nf [one;s0];invoke Context [two;ext D];
 qn ty [Add one one;E;s0;s0];invoke Scope [Add one one;s0];invoke Context [Succ (Add one one);ext E];
 ArithmeticFusedFutureAnchor.floor (seed E)].
Local Ltac credit D E h := eapply transitive with (t:=frame_capacity D E);[unfold frame_capacity;ArithmeticFusedZeroSelection.pick|exact h].

Section Witness.
Variables (G:list formula) (P:W) (I D E:term).
Let Q:=core P.
Context (m:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (price:derives G (Le (frame_capacity D E) (srcb Q)))
 (sp:derives G (ArithmeticTypedOffsetPrefix.state Q one D one E))
 (sc:derives G (fact (sct Q) (Succ (scb Q)) Context [one;D]))
 (mi:derives G (ArithmeticTypingOffsetSetup.conditions (reamount Q one I)))
 (ib:derives G (Le I (ArithmeticFiniteSetActions.capacity (Succ (cb Q)))))
 (available:derives G (Le one (act Q)))
 (root:derives G (Le (ArithmeticFusedFutureGuardedWorld.root P) one))
 (reach:derives G (Le one (ArithmeticFusedFutureGuardedWorld.reach P)))
 (wr:derives G (ArithmeticFusedFutureGuardedWorld.room P)).
Let srcm:=ArithmeticTypingOffsetSetup.source_original G Q m.
Let offm:=original_model G Q m.
Let sh:=shift_model G Q m.
Let st:=ArithmeticTypingOffsetModels.target_original G Q m.
Let nrm:=ArithmeticTypingOffsetSetup.target_auxiliary G Q m.
Let nr0:=ArithmeticTypingOffsetSetup.source_auxiliary G Q m.
Let cap0:derives G (Le capacity (srcb Q)):=ltac:(credit D E price).
Let nums:=grade_rows _ _ _ srcm cap0.
Let num:=and_left _ _ _ nums.
Let low0:=ArithmeticTypingOffsetModels.old_fact G Q Natural [nc 0;Zero] m num.
Let base0:=ArithmeticTypingOffsetModels.source_input_bound G Q m.
Let off0:derives G (Le (srcb Q) (offsetb Q)):=transitive _ _ _ _ base0
 (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m)).
Let seed0:derives G (Le (srcb Q) (ArithmeticFixedOriginInterpretation.seed Q)):=
 transitive _ _ _ _ (ArithmeticTypingOffsetModels.source_scope_bound _ Q m) (ArithmeticAdditionCancellation.extend_right _ _ _).
Let high0:=ArithmeticTypingOffsetModels.source_target_bound G Q m.
Let hnorm:=transitive _ _ _ _ high0 (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q m).
Let sm0:=ArithmeticTypingOffsetModels.source_scope_bound G Q m.
Let rz:=ArithmeticTypingOffsetOperations.old_offset_fact G Q Natural [nc 0;Zero] m num.
Let sscope:derives G (fact (src Q) (Succ (srcb Q)) Scope [one;s0]):=
 ltac:(eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact srcm|exact num|apply eq_reflexivity|credit D E price]).
Let norm:derives G (normalized (aux Q) (srcb Q) nf [one;s0]):=ltac:(eapply ArithmeticNormalConstructors.atomic;[exact nr0|
 eapply (ArithmeticNormalConstructors.leaf _ false);[exact nr0|exact sscope|credit D E price]|credit D E price]).
Let cs:derives G (fact (sct Q) (Succ (scb Q)) Context [two;ext D]):=ltac:(
 eapply ArithmeticContextConstructors.extension;[apply ArithmeticTypingOffsetModels.scope_original;exact m|exact sc|
  exact (ArithmeticTypingOffsetModels.old_scope_fact _ _ _ _ m sscope)|
 eapply transitive;[credit D E price|exact sm0]]).
Let zoff:derives G (off Q Zero one s0 s0):=ltac:(
 eapply (ArithmeticOffsetShiftConstructors.copy _ false (offsetb Q) _ _ _ _ _ _ Zero);
 [exact sh|apply reflexive|exact rz|apply eq_reflexivity|eapply transitive;[credit D E price|exact off0]]).
Let soff:derives G (off Q one one s0 s0):=ltac:(
 eapply (ArithmeticOffsetShiftConstructors.copy _ false (offsetb Q) _ _ _ _ _ _ Zero);
 [exact sh|apply reflexive|exact rz|apply eq_reflexivity|eapply transitive;[credit D E price|exact off0]]).
Let high_sort:derives G (normalized (ArithmeticTypingOffsetParameters.out_aux Q) (ArithmeticTypingOffsetParameters.out_aux_bound Q)
  ty [Add one one;E;s0;s0]):=ltac:(eapply (ArithmeticAuxiliaryTypingConstructors.sort _ _ _ _ _ _ _ _ Zero);
 [exact nrm|apply ArithmeticTypingOffsetSetup.original_auxiliary_capacity;exact m|field sp|exact low0|
 eapply transitive;[credit D E price|exact hnorm]]).
Definition parent_insertion:derives G (ArithmeticFusedFutureInsertions.world Q one I one D Zero E).
Proof.
 apply and_intro;[exact (ArithmeticTypingOffsetSetup.insertion_model _ (reamount Q one I) mi)|].
 apply and_intro;[exact available|apply and_intro;[exact ib|apply and_intro;[|field sp]]].
 eapply (ArithmeticTypedOffsetPrefix.realize _ (reamount Q one I));[exact mi|exact sc|exact sp|].
 eapply transitive;[credit D E price|exact seed0].
Defined.

Definition physical:derives G (ArithmeticFusedFutureGuardedWorld.possible P two (ext D) subject s0 one I one (ext E) image s0).
Proof.
 apply and_intro;[apply and_intro|apply and_intro;[eapply ground_shift;[exact offm|exact sh|eapply transitive;[exact cap0|exact off0]]|exact soff]].
 - apply and_intro;[|apply and_intro;[exact reach|apply and_intro;[|exact wr]]].
   + eapply left_equality;[apply symmetry;apply arithmetic,addition_successor|].
     eapply left_equality;[apply symmetry,successor;apply arithmetic,addition_zero|apply ArithmeticSuccessorDeductions.successor_monotone;exact root].
   + apply ArithmeticFusedFutureInsertionEnvelope.enter;eapply transitive;[credit D E price|exact seed0].
 - eapply (ArithmeticFusedFutureInsertionBinder.extend _ Q one I one D Zero E s0 s0 (nc 0) Zero);
    [exact m|exact parent_insertion|exact cs|exact zoff|exact norm|exact num|exact high_sort].
Defined.

Definition paid_edge : derives G (And (Le (Add Zero one) (ArithmeticFusedFutureGuardedWorld.reach P))
 (ArithmeticFusedGradedPaths.possible P (seed E) Zero two (ext D) subject s0 one I one (ext E) image s0)).
Proof.
 apply and_intro;[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|exact reach]|].
 apply and_intro;[apply and_intro;[exact physical|]|apply ArithmeticFusedBinderAllowance.start,reflexive].
 eapply (ArithmeticFusedLookupRecovery.construct _ Q (seed E));[exact m|].
 apply and_intro;[|apply and_intro;[apply reflexive|eapply transitive;[credit D E price|exact sm0]]].
 eapply ArithmeticCheckerFacts.two_equal;[|apply eq_reflexivity|].
 - eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity].
 - eapply ArithmeticContextConstructors.extension;[exact st|field sp| |].
   + eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact st|exact low0|apply eq_reflexivity|
       eapply transitive;[credit D E price|exact high0]].
   + eapply transitive;[credit D E price|exact high0].
Defined.
End Witness.

(** Build the previous top prefix from the source Wf judgment. The extended
    physical context and both offsets thus come from the literal constructors. *)
Definition source_capacity D := sum [frame_capacity D (ext D);ext D;one;
 invoke Scope [Add one Zero;s0];qn an [Add one Zero;s0];qn nf [Add one Zero;s0];qn ty [Add one Zero;D;s0;s0]].
Local Ltac source_credit D h := eapply transitive with (t:=source_capacity D);
 [unfold source_capacity;ArithmeticFusedZeroSelection.pick|exact h].
Section Source.
Variables (G:list formula) (P:W) (D:term).
Let Q:=core P.
Context (m:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (room:derives G (Le (source_capacity D) (srcb Q)))
 (formed:derives G (normalized (aux Q) (srcb Q) wf [one;D])).
Let fc:derives G (Le (frame_capacity D (ext D)) (srcb Q)):=ltac:(source_credit D room).
Let typed0:=ArithmeticTypedOffsetPrefix.initial _ Q one D m formed.
Let depth0:=ArithmeticTypingOffsetCarrier.wf_scope _ Q one D m formed.
Let model0:=ArithmeticTypingOffsetSetup.source_original _ Q m.
Let n0:=ArithmeticTypingOffsetSetup.source_auxiliary _ Q m.
Let grade0:=and_left _ _ _ (grade_rows _ _ _ model0 ltac:(credit D (ext D) fc)).
Let grade1:=ArithmeticTypingOffsetModels.old_fact _ Q Natural [nc 0;Zero] m grade0.
Let src_dst:=transitive _ _ _ _ (ArithmeticTypingOffsetModels.source_target_bound _ Q m)
 (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q m).
Let scope:derives G (fact (src Q) (Succ (srcb Q)) Scope [Add one Zero;s0]):=ltac:(
 eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact model0|exact grade0|apply eq_reflexivity|source_credit D room]).
Definition initial_prefix : derives G (ArithmeticTypedOffsetPrefix.state Q one D one (ext D)).
Proof.
 eapply (ArithmeticTypedOffsetPrefix.extension _ Q one D Zero D s0 (nc 0) Zero (srcb Q) (src Q));
 [exact m|eapply transitive;[source_credit D room|exact (ArithmeticTypingOffsetModels.source_input_bound _ Q m)]|
 exact depth0|exact typed0|exact model0|exact (ArithmeticTypingOffsetModels.source_context_bound _ Q m)|exact scope| | |exact grade1|].
 - eapply (ArithmeticAuxiliaryTypingConstructors.sort _ _ _ _ _ _ _ _ Zero);
   [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q m)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q m)|
   field typed0|exact grade1|eapply transitive;[source_credit D room|exact src_dst]].
 - eapply ArithmeticTypingOffsetInsertion.auxiliary_fact;[exact m|].
   eapply ArithmeticNormalConstructors.atomic;[exact n0| |source_credit D room].
   eapply (ArithmeticNormalConstructors.leaf _ false);[exact n0|exact scope|source_credit D room].
 - eapply transitive;[source_credit D room|].
   eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ Q m)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition from_context I
 (mi:derives G (ArithmeticTypingOffsetSetup.conditions (reamount Q one I)))
 (ib:derives G (Le I (ArithmeticFiniteSetActions.capacity (Succ (cb Q)))))
 (available:derives G (Le one (act Q)))
 (root:derives G (Le (ArithmeticFusedFutureGuardedWorld.root P) one))
 (reach:derives G (Le one (ArithmeticFusedFutureGuardedWorld.reach P)))
 (wr:derives G (ArithmeticFusedFutureGuardedWorld.room P)):
 derives G (And (Le (Add Zero one) (ArithmeticFusedFutureGuardedWorld.reach P))
 (ArithmeticFusedGradedPaths.possible P (seed (ext D)) Zero two (ext D) subject s0 one I one (ext (ext D)) image s0)).
Proof. exact (paid_edge G P I D (ext D) m fc initial_prefix depth0 mi ib available root reach wr). Defined.
End Source.

Lemma source_capacity_ren D f : rn f (source_capacity D)=source_capacity (rn f D).
Proof.
 unfold source_capacity,frame_capacity,seed,sum;cbn [fold_right rn rename_term].
 unfold ArithmeticNormalizedProgram.query;rewrite ?ArithmeticFusedFutureAnchor.floor_ren,
 !ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite !binary_rename;reflexivity.
Qed.
Definition separated P D I := And
 (And (Le (Add Zero one) (ArithmeticFusedFutureGuardedWorld.reach P))
  (ArithmeticFusedGradedPaths.possible P (seed (ext D)) Zero two (ext D) subject s0 one I one (ext (ext D)) image s0))
 (All (Not (off (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S (core P)) Zero (Var 0) subject image))).
Definition witness P D := exists_block 1 (ArithmeticFiniteSetActions.capacity (Succ (cb (core P))))
 (separated (ArithmeticFusedFutureGuardedWorld.up0 1 P) (up 1 D) (Var 0)).
Definition separation G P D (m:derives G (ArithmeticTypingOffsetSetup.conditions (core P)))
 (room:derives G (Le (source_capacity D) (srcb (core P))))
 (formed:derives G (normalized (aux (core P)) (srcb (core P)) wf [one;D]))
 (available:derives G (Le one (act (core P))))
 (root:derives G (Le (ArithmeticFusedFutureGuardedWorld.root P) one))
 (reach:derives G (Le one (ArithmeticFusedFutureGuardedWorld.reach P)))
 (wr:derives G (ArithmeticFusedFutureGuardedWorld.room P)): derives G (witness P D).
Proof.
 pose (L:=ArithmeticFiniteSetActions.capacity (Succ (cb (core P)))).
 pose proof (push 1 L G _ m) as mm;unfold raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (push 1 L G _ room) as rm;unfold raise in rm;cbn [rename_formula] in rm;rewrite source_capacity_ren in rm.
 pose proof (push 1 L G _ formed) as sf;unfold raise in sf;rewrite ArithmeticNormalizedFacts.fact_rename in sf.
 pose proof (push 1 L G _ wr) as env;unfold raise in env;rewrite ArithmeticFusedFutureGuardedWorld.room_ren in env.
 unfold witness;eapply (ArithmeticBoundedBlockMapping.map_block 1 L);
   [|exact (ArithmeticTypingOffsetReamount.construct _ _ _ m available)].
 apply and_intro.
 - eapply from_context;[apply under;exact mm|apply under;exact rm|apply under;exact sf|apply here|
    apply under,here|apply under;exact (push 1 L G _ available)|apply under;exact (push 1 L G _ root)|
    apply under;exact (push 1 L G _ reach)|apply under;exact env].
 - assert (cf:derives G (Le capacity (offsetb (core P)))).
   { eapply transitive;[|apply ArithmeticOffsetSubstitutionCarrier.source_to_offset;exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ m)].
     eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_input_bound _ _ m)].
     eapply transitive with (t:=frame_capacity D (ext D));[unfold frame_capacity;ArithmeticFusedZeroSelection.pick|source_credit D room]. }
   pose proof (push 1 L G _ (original_model _ _ m)) as orig;unfold raise in orig;rewrite model_rename in orig.
   pose proof (push 1 L G _ (shift_model _ _ m)) as shifts;unfold raise in shifts;rewrite ArithmeticOffsetShiftProgram.model_rename in shifts.
   pose proof (push 1 L G _ cf) as money.
   match goal with |-derives (?h::_) _ =>
     pose proof (renaming _ _ Datatypes.S (under _ h _ orig)) as rr;
     pose proof (renaming _ _ Datatypes.S (under _ h _ shifts)) as rt;
     pose proof (renaming _ _ Datatypes.S (under _ h _ money)) as rc end.
   rewrite model_rename in rr;rewrite ArithmeticOffsetShiftProgram.model_rename in rt.
   apply all_intro;eapply no_prefix;[exact rr|exact rt|exact rc].
Defined.
End ArithmeticFusedCapturedCutoff.
Print Assumptions ArithmeticFusedCapturedCutoff.ground_shift.
Print Assumptions ArithmeticFusedCapturedCutoff.no_prefix.
Print Assumptions ArithmeticFusedCapturedCutoff.separation.
