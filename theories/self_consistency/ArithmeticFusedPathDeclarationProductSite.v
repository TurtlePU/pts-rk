(** A strict source formation occurrence, a compact cutoff read, and a
    real offset valuation in the destination context. Product descent
    keeps the same three checkers, original clock and context window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticCapturedBinderRows ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetTemplate
 ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderOffsets ArithmeticSortedLookupMap ArithmeticTypedOffsetPrefix ArithmeticOffsetShiftProgram ArithmeticTypingOffsetParameters
 ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticTypedSourcePackets ArithmeticReadbackNormalTransport
 ArithmeticCallSyntax ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticFusedSymbolicVectorClock ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticPairEnvelope ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticInductionSyntax ArithmeticClauseRenaming.
Module ArithmeticFusedPathDeclarationProductSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation op:=ArithmeticCapturedBinderRows.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation srt:=(unary TSort).
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceiling:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value. Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation orig:=ArithmeticFusedSymbolicOffsetTemplate.original. Local Abbreviation off:=ArithmeticFusedSymbolicOffsetTemplate.offset.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Opaque iterate.
Definition slots j n C k u t c x h z D V (i:nat):=nth i[j;n;C;k;u;t;c;x;h;z;D;V]Zero.
Definition state Q K N F v (r s:nat->term):=And(Le(s 0)(low Q))(And(occ Q(s 0)(Succ(s 1))(s 2)(s 5)(srt(s 6)))
 (And(nf N(Succ(s 1))(s 5))(And(op K(s 1)(s 3)(s 4)(s 5)(s 7)(s 8)(s 9))(And(win(ceiling v)(s 2)(s 10))
 (And(depth(r 0)(s 3)(s 1))(pt Q F r(s 1)(s 3)(s 2)(s 10)(s 4)(s 11))))))).
Definition result F (s:nat->term):=ty(dst F)(s 1)(s 10)(s 9)(srt(s 6)).
Definition test Q K N F v r s:=Imp(state Q K N F v r s)(result F s).
Lemma state_ren Q K N F v r s g:rename_formula g(state Q K N F v r s)=
 state(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)(ren g s).
Proof. unfold state,depth;cbn [rename_formula];rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticCapturedBinderRows.row_ren,ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedSymbolicOffsetEvidence.point_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren;reflexivity. Qed.
Lemma result_ren F s g:rename_formula g(result F s)=result(O.rename_parameters g F)(ren g s).
Proof. unfold result;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma test_sub Q K N F v r s g:subst_formula g(test Q K N F v r s)=
 test(subst_parameters g Q)(subst_parameters g K)(subst_parameters g N)(O.subst_parameters g F)(sub g v)(fun i=>sub g(r i))(fun i=>sub g(s i)).
Proof. unfold test,state,result,occ,depth,op,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query,ceiling;cbn [subst_formula];
 rewrite !ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticTypingRowDescent.result_sub,ArithmeticCallSyntax.invoke_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 fact_subst,ArithmeticTypedSourcePackets.read_subst,ArithmeticFusedSymbolicTargetWindow.window_sub,ArithmeticFusedSymbolicOffsetEvidence.point_sub,
 !ArithmeticTypedVariable.unary_subst,iterate_subst;reflexivity. Qed.
Lemma bounded_test Q K N F v r s:bounded(test Q K N F v r s).
Proof. unfold test,state,result,occ,op,depth,win,ArithmeticPairEnvelope.envelope,pt,ArithmeticProjectedBinderOffsets.value,ArithmeticProjectedBinderWeakening.typed,ArithmeticFusedSymbolicOffsetRoot.map0;
 repeat first[apply ArithmeticTypedOffsetPrefix.state_bounded|apply ArithmeticOffsetShiftProgram.fact_bounded|apply ArithmeticSortedLookupMap.mapped_bounded|
 apply ArithmeticTypingRowDescent.result_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|
 apply fact_bounded|apply bounded_and|apply bounded_imp|constructor]. Qed.
Definition cap F v:=Add(O.out_aux_bound F)(iterate 1200 v).
Lemma cap_ren F v g:rn g(cap F v)=cap(O.rename_parameters g F)(rn g v).
Proof. unfold cap;cbn [rename_term];rewrite iterate_rename;reflexivity. Qed.
Definition fit G Q K N F v r s (q:derives G(bp Q v))(p:derives G(bp K(ceiling v)))(ss:derives G(state Q K N F v r s)):
 forall i,i<12->derives G(Le(s i)(cap F v)).
Proof.
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ ss))). pose(ops:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ss)))).
 pose(window:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ss))))).
 pose(point:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ss)))))).
 pose(value:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(bound:=fun i=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field G(normal_bound Q)(normal_table Q)ArithmeticNormalizedProgram.Typing[Succ(s 1);s 2;s 5;srt(s 6)]i old).
 pose(raw:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 3;s 4;s 5;s 7]i(and_left _ _ _ ops))).
 pose(read0:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i(and_right _ _ _ ops)).
 pose(qb:=and_right _ _ _ q). pose(below:=increasing 1150 G v). assert(up0:derives G(Le(ceiling v)(iterate 1200 v)))by(apply height_monotone;lia).
 assert(qn:derives G(Le(normal_bound Q)(ceiling v)))by(exact(transitive _ _ _ _ qb below)).
 pose(ctx:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ window(transitive _ _ _ _ (bound 1)qn)).
 assert(stamp:derives G(Le(s 0)(iterate 1200 v)))by(eapply transitive;[exact(and_left _ _ _ ss)|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact qb|eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]]]).
 assert(grade:derives G(Le(s 6)(ceiling v)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(transitive _ _ _ _ (bound 3)qn)]).
 assert(v0:derives G(Le(s 11)(O.out_aux_bound F)))by(exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[s 1;s 10;s 4;s 11]3 value)).
 intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] hi;try lia.
 all:try solve[eapply transitive;[exact v0|apply ArithmeticAdditionCancellation.extend_right]].
 all:eapply transitive with(t:=iterate 1200 v);[|apply ArithmeticDigitBounds.extend_left].
 all:try assumption.
 all:eapply transitive;[|exact up0];first[exact grade|exact(transitive _ _ _ _ (bound 1)qn)|exact(transitive _ _ _ _ (bound 2)qn)|
 exact(transitive _ _ _ _ (raw 0)(and_left _ _ _ p))|exact(transitive _ _ _ _ (raw 1)(and_left _ _ _ p))|exact(transitive _ _ _ _ (raw 3)(and_left _ _ _ p))|
 exact(transitive _ _ _ _ (read0 0)(and_right _ _ _ p))|exact(transitive _ _ _ _ (read0 2)(and_right _ _ _ p))|exact(transitive _ _ _ _ (read0 3)(and_right _ _ _ p))].
Qed.
End ArithmeticFusedPathDeclarationProductSite.
Print Assumptions ArithmeticFusedPathDeclarationProductSite.fit.
