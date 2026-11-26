(** Enlarging a set of initial operator questions preserves every old
    question reachable by the fixed observer's shifts and physical passes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniformStampObservers ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedQueryInclusion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws. Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Definition included Q R:=forall G p n t l i j,derives G(key Q true p n t l i j)->derives G(key R true p n t l i j).
Lemma canonical Q R (step:included Q R):included(canon Q)(canon R).
Proof. intros G p n t l i j x;eapply or_elim;[exact x|apply or_left,here|apply or_right,and_intro;[apply step;eapply and_left;apply here|eapply and_right;apply here]]. Qed.
Definition restrict G Q R (step:included Q R)p Z i j(H:derives G(laws R p Z i j)):derives G(laws Q p Z i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k);pose(J:=ArithmeticBoundedQuantifierBlocks.context 7(rank p)G).
 assert(m:ArithmeticSourceModelWitnesses.extends G J f)by(intros A v;exact(ArithmeticBoundedQuantifierBlocks.push 7(rank p)G A v)).
 assert(room:forall h,h<7->derives J(Le(Var h)(rank(rr f p))))by(intros h b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 pose proof(m _ H)as h0;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.laws_ren in h0.
 pose(x:=ArithmeticFusedOccurrenceCopyQuerySpan.apply_laws J R(rr f p)(rn f Z)(rn f i)(rn f j)Var room h0).
 apply and_intro;[apply imp_intro;eapply imp_elim;[apply under;eapply and_left;exact x|apply(canonical Q R step);apply here]|eapply and_right;exact x].
Defined.
Theorem lift_span G Q R (step:included Q R)p n t l i j (H:derives G(span Q p n t l i j)):derives G(span R p n t l i j).
Proof. apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros K f Z m B M;pose proof(m _ H)as x;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren in x.
 eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact B|exact x|apply(restrict _ Q R step);exact M]. Qed.
Theorem lift Q R(step:included Q R):included(fixed Q)(fixed R).
Proof.
 apply canonical;intros G p n t l i j x;apply ArithmeticFusedOccurrenceCopyShiftQuery.enter.
 eapply(lift_span G Q R step);eapply imp_elim;[eapply and_left;exact x|apply eq_reflexivity].
Qed.
End ArithmeticDevelopedQueryInclusion.
Print Assumptions ArithmeticDevelopedQueryInclusion.lift.
