(** The complete initial tree remains usable when additional neutral
    operators receive requests. Compare the two finite least relations
    on the same carrier and keep the original physical mark. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticDevelopedQueryInclusion ArithmeticDevelopedOfferInclusion ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedTreeInclusion.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation shape:=ArithmeticPositiveSyntax.formula_of. Local Abbreviation rela:=ArithmeticFusedOccurrenceCopyTree.relation. Local Abbreviation op:=ArithmeticFusedOccurrenceCopyTree.operator.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyTree.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyTree.model. Local Abbreviation point:=ArithmeticFusedOccurrenceCopyTree.point.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation inc:=ArithmeticDevelopedQueryInclusion.included.
Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation closed:=ArithmeticPositiveClosureSyntax.closed.
Definition put G Q p k Z s (B:forall j,j<9->derives G(Le(s j)(rank p)))(H:derives G(point Q p k Z s)):
 derives G(shape(rela Q p k)Z(Succ(size p))).
Proof. rewrite ArithmeticFusedOccurrenceCopyTree.unfold_relation;eapply(ArithmeticWitnessAssignments.witnesses G 9(rank p)_ s B).
 rewrite ArithmeticFusedOccurrenceCopyTree.point_sub,!ArithmeticLocalAssignments.assign_up,(ArithmeticFusedOccurrenceCopyTree.point_ext Q _ p _ _ _ s);
 [exact H|intro j;apply ArithmeticLocalAssignments.assign_up|intros j b;apply ArithmeticLocalAssignments.assign_before;exact b]. Defined.
Theorem one_step G Q R (I:inc Q R)p i Z (M:derives G(model(fixed R)p Z))(B:derives G(Le(Succ i)(Succ(size p))))(H:derives G(shape(rela(fixed Q)p i)Z(Succ(size p)))):derives G(member Z i).
Proof.
 eapply imp_elim;[eapply ArithmeticPositiveClosureSyntax.use_closed;[apply ArithmeticFiniteLeastRelation.least_closed;exact M|exact B]|].
 rewrite ArithmeticFusedOccurrenceCopyTree.operator_inst;rewrite ArithmeticFusedOccurrenceCopyTree.unfold_relation in H.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 9);[|exact H]. unfold ArithmeticQuantifierBlocks.raise;pose(f:=fun j=>9+j).
 match goal with |-derives ?J _=>change(derives J (rename_formula f (shape(rela(fixed R)p i)Z(Succ(size p)))))end.
 rewrite ArithmeticPositiveSyntax.formula_rename,ArithmeticFusedOccurrenceCopyTree.relation_ren;cbn[rename_term];rewrite ArithmeticFusedOccurrenceCopyTree.size_ren.
 eapply(put _ (fixed R)(rr f p)(rn f i)(rn f Z)Var).
 - intros j bounds;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;exact bounds.
 - match goal with |- derives (?A::?L) _=>pose(v:=here L A)end.
   apply and_intro;[apply and_intro;[eapply and_left;eapply and_left;exact v|apply(ArithmeticDevelopedOfferInclusion.at_node _ Q R I);eapply and_right;eapply and_left;exact v]|eapply and_right;exact v].
Qed.
Lemma closed_under G Q R (I:inc Q R)p Z (M:derives G(model(fixed R)p Z)):derives G(closed(op(fixed Q)p)Z(Succ(size p))).
Proof.
 pose proof(renaming _ _ S M)as mm;rewrite ArithmeticFusedOccurrenceCopyTree.model_ren in mm.
 apply all_intro,imp_intro,imp_intro,imp_intro;eapply(one_step _ Q R I(rr S p)(Var 0)(shift_term Z));[do 3 apply under;exact mm| |].
 - rewrite <-ArithmeticFusedOccurrenceCopyTree.size_ren;apply under,here.
 - rewrite <-ArithmeticFusedOccurrenceCopyTree.size_ren;apply here.
Qed.
Theorem transfer G Q R(I:inc Q R)p n t l(H:derives G(good(fixed Q)p n t l)):derives G(good(fixed R)p n t l).
Proof.
 eapply ArithmeticFusedOccurrenceCopyTreeLive.open_good;[exact H|];intros K f Z m B M T;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 eapply(ArithmeticFusedOccurrenceCopyTreeLive.fresh K(fixed R)(rr f p));intros J g W v bw mw;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 pose proof(v _ T)as old;rewrite ArithmeticFusedOccurrenceCopyTree.row_ren in old.
 pose proof(v _ M)as before;rewrite ArithmeticFusedOccurrenceCopyTree.model_ren in before.
 apply(ArithmeticFusedOccurrenceCopyTreeLive.pack J(fixed R)_ _ _ _ W bw mw);apply and_intro;[eapply and_left;exact old|].
 eapply ArithmeticPositiveMonotonicity.use_included;[|eapply and_left;exact old|eapply and_right;exact old].
 eapply ArithmeticFiniteLeastRelation.below_included;[exact before|exact bw|exact(closed_under _ Q R I _ W mw)].
Qed.
End ArithmeticDevelopedTreeInclusion.
Print Assumptions ArithmeticDevelopedTreeInclusion.transfer.
