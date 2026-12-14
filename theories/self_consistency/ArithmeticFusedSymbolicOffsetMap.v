(** Extend the sorted lookup map using the declaration's actual
    Substitute and ReadN rows. A literal source sort remains that same
    sort in the target context at this very step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedSortedLookup ArithmeticTypedOffsetPrefix ArithmeticPolynomialWorkerScope ArithmeticModelCarrier
 ArithmeticScopeSerialization ArithmeticTypingOffsetInsertion ArithmeticOffsetSubstitutionSetup ArithmeticSortedLookupExtension ArithmeticSortedLookupMap ArithmeticTypingOffsetOrigin
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicReachedSort ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticArgumentPruning.
Module ArithmeticFusedSymbolicOffsetMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation rn:=rename_term.
Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth. Local Abbreviation data:=ArithmeticProjectedBinderBudget.data. Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation map0:=ArithmeticFusedSymbolicOffsetRoot.map0. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation val:=ArithmeticProjectedBinderOffsets.value.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition step G Q F v n0 D0 x A k E u V C a b raw h n V1 (mf:derives G (alloc F v))(mq:derives G (conditions Q))
 (small:derives G (Le (syntax_bound Q)v))(space:derives G (Le (xt E b)(width v)))(nn:derives G (Le n (data v)))(bb:derives G (Le b(data v)))
 (normal:derives G (nf (dst F) n b))(old:derives G (val F n0 D0 x A k E u V))(mapped:derives G (map0 Q F C E k V))
 (shift:derives G (ArithmeticTypingOffsetOrigin.shifted F Zero V V1))(op:derives G (row Q n k u a raw h b)):
 derives G (map0 Q F (xt C a)(xt E b)(Succ k)V1).
Proof.
 pose (m:=and_left _ _ _ mf). pose (ms:=ArithmeticTypingOffsetModels.scope_original _ _ m). pose (mt:=ArithmeticTypingOffsetModels.target_original _ _ m).
 assert (scope:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (data v))(O.scope_bound F))) by
 (eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ mf))|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ m)]]).
 pose (sc:=ArithmeticProjectedBinderOffsets.domain_scope G F (data v) n b m scope nn bb normal).
 pose (code:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ ms mt (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ m)sc).
 assert (sh:derives G (fact (O.out_original F)(Succ(O.out_bound F)) Shift [Zero;V;V1])) by
 (eapply ArithmeticModelCarrier.original_fact;[exact (ArithmeticTypingOffsetInsertion.raw_target _ _ m)|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))|exact mt|exact shift]).
 eapply (ArithmeticSortedLookupExtension.extension G (syntax_bound Q)(syntax_table Q)(O.out_bound F)(O.out_original F) C E k V a b V1).
 - apply and_intro;[exact (original_model _ _ mq)|apply and_intro;[exact mt|apply and_intro;[exact (ArithmeticProjectedSortedLookup.smaller _ _ _ _ mf small)|apply and_intro;[exact mapped|apply and_intro;[|apply and_intro;[exact code|apply and_intro;[exact (ArithmeticProjectedSortedLookup.price _ _ _ _ _ _ mf small space)|exact sh]]]]]]].
   exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ old))).
 - intros J f c cv move num;apply imp_intro.
   pose proof (move _ mq) as mm;rewrite conditions_rename in mm.
   pose proof (move _ op) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
   apply symmetry;eapply ArithmeticFusedSymbolicReachedSort.fixed;[apply under;exact mm|apply under;exact rr|apply here].
Qed.
End ArithmeticFusedSymbolicOffsetMap.
Print Assumptions ArithmeticFusedSymbolicOffsetMap.step.
