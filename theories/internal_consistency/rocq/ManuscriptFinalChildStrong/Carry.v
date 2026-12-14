(** Keep the parent site and its recursive services when a previous port
    opens its certificate. This allows the family prefix to depend on
    the selected domain. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChildStrong Require Run Read.
From ManuscriptFinalWalk Require Main.
From ManuscriptFinalChild Require Select.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptComparisonNodes Require SelectedNode PairDispatch TaggedNode ClauseView.
From ManuscriptPassSize Require SourcePhases.
From ManuscriptArithmeticDecoration Require TagPackets TagInductionChildren.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Lemma site G e c v k a b J f(m:mv G J f)(seen:Walk.site G e c v k a b):
 Walk.site J(act f e)(rn f c)(act f v)k(act f a)(act f b).
Proof.
 pose proof(PairDispatch.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m seen)as moved.
 rewrite TagPackets.ceiling_ren in moved;exact moved.
Qed.
Lemma rest_comp e p v f g:
 Walk.rest(act g(act f e))p v=Walk.rest(act(fun i=>g(f i))e)p v.
Proof.
 unfold Walk.rest,Request.choice,Request.prefix,Request.funds,Request.stage,
 Contract.context,Contract.parameters,Schema.trace,act;rewrite !ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Lemma children G e k a b J f(m:mv G J f)(calls:Main.children G e k a b):
 Main.children J(act f e)k(act f a)(act f b).
Proof.
 intros I g h i inside v p fit label tag more guard.
 pose(move:=Select.compose _ _ _ _ _ m h).
 apply(calls I _ move i inside v).
 - intros j bound;change(derives I(Le(v j)(rn (fun i=>g(f i))(e 0)))).
   rewrite <-ArithmeticEquality.rename_term_comp;apply fit,bound.
 - rewrite <-TaggedNode.subgoals_ren,TagInductionChildren.mapped_nth in label.
   rewrite ArithmeticEquality.rename_term_comp in label;exact label.
 - unfold p,SelectedNode.subtree,Schema.trace,act in tag|-*;rewrite !ArithmeticEquality.rename_term_comp in tag;exact tag.
 - rewrite rest_comp in more;unfold p,SelectedNode.subtree,act in more|-*;
   rewrite ArithmeticEquality.rename_term_comp in more;exact more.
 - destruct guard as [ok rw codes];constructor;[|exact rw|].
   + unfold Schema.trace,act in ok|-*;rewrite ArithmeticEquality.rename_term_comp in ok;exact ok.
   + intros j lim;pose proof(codes j lim)as size;unfold act in size;rewrite ArithmeticEquality.rename_term_comp in size;exact size.
Qed.
Lemma same_label G e c v k a b i s T (seen:Walk.site G e c v k a b)
 (at_registers:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj(a 0)(a 1)s T))):
 derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj(v 0)(v 1)s T)).
Proof.
 pose proof(SelectedNode.original_judgment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ seen)as label.
 rewrite SelectedNode.judgment in label.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ label)as [d [C _]].
 eapply transitivity;[exact at_registers|];apply ArithmeticTypedSourceApplicationRules.tj_equal;
 first[exact d|exact C|apply eq_reflexivity].
Qed.
Print Assumptions children.
Print Assumptions same_label.
