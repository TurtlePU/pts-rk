(** A single well-formed sort declaration at an empty root can exceed the
    context cap of every physical restart with the same selected setup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticBinaryConstructors
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticAuxiliaryTypingConstructors ArithmeticNormalConstructors
 ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticNumericEnvelopes ArithmeticNaturalTotality
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetOperations ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftProgram ArithmeticOffsetShiftConstructors
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertionEnvelope ArithmeticContextConstructors ArithmeticAdditionOrder
 ArithmeticNumericFiniteModel ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroSelection
 ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetReamount ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertions ArithmeticFiniteSetActions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticFixedOriginInterpretation ArithmeticPairEnvelope ArithmeticParallelPassBudget.
Module ArithmeticFusedCapturedOversize.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation W := ArithmeticFusedFutureGuardedWorld.parameters.
Local Abbreviation core := ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation Q := ArithmeticTypingOffsetParameters.parameters.
Local Abbreviation src := ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation table0 := ArithmeticTypingOffsetParameters.src_original.
Local Abbreviation one := (Succ Zero).
Local Abbreviation empty0 := (atom StructuralCodes.GEmpty).
Local Abbreviation sort0 a := (unary StructuralCodes.TSort a).
Definition destination a := binary StructuralCodes.GExtend empty0 (sort0 a).
Local Abbreviation s0 := (sort0 (nc 0)).
Local Abbreviation extend0 E := (binary StructuralCodes.GExtend E s0).
Local Abbreviation qn := ArithmeticNormalizedProgram.query.
Local Abbreviation normal := ArithmeticNormalizedProgram.Normal.
Local Abbreviation atomic := ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation typing := ArithmeticNormalizedProgram.Typing.
Local Abbreviation wf := ArithmeticNormalizedProgram.Wf.
Local Abbreviation sum := ArithmeticFusedZeroSelection.sum.
Local Abbreviation seed := ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation cap := ArithmeticFiniteSetActions.capacity.
Definition heads a := sum [one;destination a;invoke Natural [nc 0;Zero];qn wf [Zero;empty0];
 invoke Scope [Add Zero Zero;sort0 a];qn atomic [Add Zero Zero;sort0 a];qn normal [Add Zero Zero;sort0 a];
 qn typing [Add Zero Zero;empty0;sort0 a;s0];extend0 (destination a);
 invoke Scope [Zero;s0];qn atomic [Zero;s0];qn normal [Zero;s0];invoke Context [one;extend0 empty0];
 qn typing [Add Zero one;destination a;s0;s0];
 ArithmeticOffsetShiftProgram.query Zero one s0 s0;ArithmeticOffsetShiftProgram.query one one s0 s0].
Definition size i := Add (ArithmeticNumericEnvelopes.head_limit i)
 (heads (Exp (ArithmeticNumericEnvelopes.ambient i))).
Lemma heads_sub a f : subst_term f (heads a)=heads (subst_term f a).
Proof. unfold heads,destination,sum,qn;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma size_sub i f : subst_term f (size i)=size (subst_term f i).
Proof. unfold size;cbn [subst_term];rewrite heads_sub;reflexivity. Qed.
Lemma size_ren i f : rename_term f (size i)=size (rename_term f i).
Proof. unfold size,heads,destination,sum,qn;cbn [fold_right rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma heads_mono G a b (h:derives G (Le a b)) : derives G (Le (heads a) (heads b)).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (heads (Var 0)) G (fun _=>a) (fun _=>b) (fun _=>h)) as k.
 rewrite !heads_sub in k;exact k. Qed.
Local Ltac pay h := lazymatch type of h with derives _ (Le ?b _) => eapply transitive with (t:=b) end;[unfold heads;ArithmeticFusedZeroSelection.pick|exact h].
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition point (P:W) i I a := And (ArithmeticFusedFutureGuardedWorld.possible P one (extend0 empty0) s0 s0 one I one (extend0 (destination a)) s0 s0)
 (Le (Succ i) (extend0 (destination a))).
Definition build G (P:W) i I a
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (core P)))
 (mi:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (core P) one I)))
 (ib:derives G (Le I (cap (Succ (ArithmeticTypingOffsetParameters.context_bound (core P))))))
 (paid:derives G (Le one (ArithmeticTypingOffsetParameters.amount (core P))))
 (root:derives G (Le (ArithmeticFusedFutureGuardedWorld.root P) Zero))
 (reach:derives G (Le one (ArithmeticFusedFutureGuardedWorld.reach P)))
 (room:derives G (ArithmeticFusedFutureGuardedWorld.room P))
 (cost:derives G (Le (heads a) (src (core P))))
 (grade:derives G (fact (table0 (core P)) (Succ (src (core P))) Natural [a;i])) :
 derives G (point P i I a).
Proof.
 pose (q:=core P).
 pose proof (ArithmeticTypingOffsetSetup.source_original _ q m) as r.
 pose proof (ArithmeticTypingOffsetSetup.source_auxiliary _ q m) as aux.
 pose proof (ArithmeticTypingOffsetModels.source_target_bound _ q m) as out0.
 pose proof (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ q m) as aux0.
 pose proof (ArithmeticTypingOffsetModels.old_fact _ q Natural [a;i] m grade) as high.
 assert (z:derives G (fact (table0 q) (Succ (src q)) Natural [nc 0;Zero]))
   by (apply ArithmeticNumericConstructors.zero;[exact r|pay cost]).
 pose proof (ArithmeticTypingOffsetModels.old_fact _ q Natural [nc 0;Zero] m z) as zh.
 assert (formed:derives G (ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux q) (Succ (src q)) wf [Zero;empty0]))
   by (eapply ArithmeticAuxiliaryTypingConstructors.wf_empty;[exact aux|apply reflexive|pay cost]).
 pose proof (ArithmeticTypedOffsetPrefix.initial _ q Zero empty0 m formed) as base.
 pose proof (ArithmeticTypingOffsetCarrier.wf_scope _ q Zero empty0 m formed) as sc.
 assert (ss:derives G (fact (table0 q) (Succ (src q)) Scope [Add Zero Zero;sort0 a]))
   by (eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ i);[exact r|exact grade|apply eq_reflexivity|pay cost]).
 assert (small:derives G (Le (destination a) (seed q))).
 { eapply transitive;[pay cost|eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ q m)|apply ArithmeticAdditionCancellation.extend_right]]. }
 assert (ext:derives G (ArithmeticTypedOffsetPrefix.state q Zero empty0 one (destination a))).
 { eapply (ArithmeticTypedOffsetPrefix.extension _ q Zero empty0 Zero empty0 (sort0 a) (nc 0) Zero (src q) (table0 q));
   [exact m|eapply transitive;[pay cost|exact (ArithmeticTypingOffsetModels.source_input_bound _ q m)]|exact sc|exact base|exact r|
    exact (ArithmeticTypingOffsetModels.source_context_bound _ q m)|exact ss| | |exact zh|exact small].
   - eapply (ArithmeticAuxiliaryTypingConstructors.sort _ _ _ _ _ _ _ _ i);
      [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ q m)|exact aux0|field base|exact high|
       eapply transitive;[pay cost|eapply transitive;[exact out0|exact aux0]]].
   - eapply ArithmeticTypingOffsetInsertion.auxiliary_fact;[exact m|].
     eapply ArithmeticNormalConstructors.atomic;[exact aux| |pay cost].
     eapply (ArithmeticNormalConstructors.leaf _ false);[exact aux|exact ss|pay cost]. }
 assert (parent:derives G (ArithmeticFusedFutureInsertions.world q one I Zero empty0 Zero (destination a))).
 { apply and_intro;[exact (ArithmeticTypingOffsetSetup.insertion_model _ _ mi)|].
   apply and_intro;[exact paid|apply and_intro;[exact ib|apply and_intro;[|field ext]]].
   eapply (ArithmeticTypedOffsetPrefix.realize _ (ArithmeticTypingOffsetReamount.at_amount q one I));assumption. }
 assert (scope0:derives G (fact (table0 q) (Succ (src q)) Scope [Zero;s0]))
   by (eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact r|exact z|apply eq_reflexivity|pay cost]).
 pose proof (ArithmeticTypingOffsetOperations.old_offset_fact _ q Natural [nc 0;Zero] m z) as offnum.
 assert (offb:derives G (Le (src q) (ArithmeticTypingOffsetParameters.offset_bound q))).
 { eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound _ q m)|
   apply ArithmeticOffsetSubstitutionCarrier.source_to_offset;exact (ArithmeticTypingOffsetModels.substitution_conditions _ q m)]. }
 assert (copy0:forall k,derives G (Le (ArithmeticOffsetShiftProgram.query k one s0 s0) (src q))->
   derives G (ArithmeticTypingOffsetOrigin.offset q k one s0 s0)).
 { intros k h;eapply (ArithmeticOffsetShiftConstructors.copy _ false (ArithmeticTypingOffsetParameters.offset_bound q) _ _ _ _ _ _ Zero);
   [exact (ArithmeticTypingOffsetOperations.offset_model _ q m)|apply reflexive|exact offnum|apply eq_reflexivity|
    eapply transitive;[exact h|exact offb]]. }
 assert (nested:derives G (ArithmeticFusedFutureInsertions.world q one I one (extend0 empty0) one (extend0 (destination a)))).
 { eapply (ArithmeticFusedFutureInsertionBinder.extend _ q one I Zero empty0 Zero (destination a) s0 s0 (nc 0) Zero);
   [exact m|exact parent| |apply copy0;pay cost| |exact z|].
   - eapply ArithmeticContextConstructors.extension;[exact (ArithmeticTypingOffsetModels.scope_original _ q m)|exact sc|
      exact (ArithmeticTypingOffsetModels.old_scope_fact _ q _ _ m scope0)|
      eapply transitive;[pay cost|exact (ArithmeticTypingOffsetModels.source_scope_bound _ q m)]].
   - eapply ArithmeticNormalConstructors.atomic;[exact aux| |pay cost].
     eapply (ArithmeticNormalConstructors.leaf _ false);[exact aux|exact scope0|pay cost].
   - eapply (ArithmeticAuxiliaryTypingConstructors.sort _ _ _ _ _ _ _ _ Zero);
      [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ q m)|exact aux0|field ext|exact zh|
       eapply transitive;[pay cost|eapply transitive;[exact out0|exact aux0]]]. }
 apply and_intro.
 - apply and_intro;[apply and_intro;[|exact nested]|apply and_intro;apply copy0;pay cost].
   apply and_intro;[|apply and_intro;[exact reach|apply and_intro;[|exact room]]].
   + eapply right_equality;[apply ArithmeticAdditionOrder.left_zero|].
     apply ArithmeticAdditionOrder.left_monotone;exact root.
   + apply ArithmeticFusedFutureInsertionEnvelope.enter;eapply transitive;[pay cost|].
     eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ q m)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply ArithmeticNumericFiniteModel.natural_value_bound;
    [exact r|exact (and_left _ _ _ grade)|exact (and_right _ _ _ grade)]|].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|
    apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
Defined.
Local Abbreviation wide i := (Exp (ArithmeticNumericEnvelopes.ambient i)).
Local Abbreviation lifted := (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S).
Local Abbreviation block := ArithmeticBoundedQuantifierBlocks.exists_block.
Definition at_table (P:W) i I := block 1 (wide i)
 (point (lifted P) (shift_term i) (shift_term I) (Var 0)).
Definition separation (P:W) i := block 1 (cap (Succ (ArithmeticTypingOffsetParameters.context_bound (core P))))
 (at_table (lifted P) (shift_term i) (Var 0)).
Definition chosen G (P:W) i I
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (core P)))
 (mi:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (core P) one I)))
 (ib:derives G (Le I (cap (Succ (ArithmeticTypingOffsetParameters.context_bound (core P))))))
 (paid:derives G (Le one (ArithmeticTypingOffsetParameters.amount (core P))))
 (root:derives G (Le (ArithmeticFusedFutureGuardedWorld.root P) Zero))
 (reach:derives G (Le one (ArithmeticFusedFutureGuardedWorld.reach P)))
 (room:derives G (ArithmeticFusedFutureGuardedWorld.room P))
 (cost:derives G (Le (size i) (src (core P)))) : derives G (at_table P i I).
Proof.
 pose proof (ArithmeticNaturalTotality.natural_total _ _ _ i (ArithmeticTypingOffsetSetup.source_original _ _ m)
 (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) cost)) as num.
 pose proof (renaming _ _ Datatypes.S m) as pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
 pose proof (renaming _ _ Datatypes.S mi) as pi;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename in pi.
 pose proof (renaming _ _ Datatypes.S room) as pr;rewrite ArithmeticFusedFutureGuardedWorld.room_ren in pr.
 pose proof (renaming _ _ Datatypes.S cost) as pc;cbn [rename_formula] in pc;rewrite size_ren in pc.
 unfold at_table;eapply (ArithmeticBoundedBlockMapping.map_block 1 (wide i));[|exact num].
 eapply build;[apply under,under;exact pm|apply under,under;exact pi|
 apply under,under;exact (renaming _ _ Datatypes.S ib)|apply under,under;exact (renaming _ _ Datatypes.S paid)|
 apply under,under;exact (renaming _ _ Datatypes.S root)|apply under,under;exact (renaming _ _ Datatypes.S reach)|
 apply under,under;exact pr| |eapply and_right;apply here].
 eapply transitive;[apply heads_mono;apply under,here|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply under,under;exact pc].
Defined.
Definition exists_world G (P:W) i
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (core P)))
 (paid:derives G (Le one (ArithmeticTypingOffsetParameters.amount (core P))))
 (root:derives G (Le (ArithmeticFusedFutureGuardedWorld.root P) Zero))
 (reach:derives G (Le one (ArithmeticFusedFutureGuardedWorld.reach P)))
 (room:derives G (ArithmeticFusedFutureGuardedWorld.room P))
 (cost:derives G (Le (size i) (src (core P)))) : derives G (separation P i).
Proof.
 pose proof (renaming _ _ Datatypes.S m) as pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
 pose proof (renaming _ _ Datatypes.S room) as pr;rewrite ArithmeticFusedFutureGuardedWorld.room_ren in pr.
 pose proof (renaming _ _ Datatypes.S cost) as pc;cbn [rename_formula] in pc;rewrite size_ren in pc.
 unfold separation;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ArithmeticTypingOffsetReamount.construct _ _ _ m paid)].
 eapply chosen;[apply under,under;exact pm|apply here|apply under,here|
 apply under,under;exact (renaming _ _ Datatypes.S paid)|apply under,under;exact (renaming _ _ Datatypes.S root)|
 apply under,under;exact (renaming _ _ Datatypes.S reach)|apply under,under;exact pr|apply under,under;exact pc].
Defined.
End ArithmeticFusedCapturedOversize.
Print Assumptions ArithmeticFusedCapturedOversize.exists_world.
