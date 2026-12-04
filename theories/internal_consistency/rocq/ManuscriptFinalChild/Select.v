(** The local proof digit and the particular measured formation are both
    opened from the same physical child in the original trace. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptFinalChild Require Stage.
From ManuscriptPassSize Require SourcePhases SourceSlots.
From ManuscriptWholeStart Require Child.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptFormationOffer Require Measured.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma compose G J I f g (m:mv G J f)(l:mv J I g):mv G I(fun i=>g(f i)).
Proof. intros F P;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(l _ (m _ P)). Qed.
Lemma target_ren t tags d C T p f i:
 rn f(Trace.target t tags d C T p i)=Trace.target(act f t)(rn f tags)(rn f d)(rn f C)(rn f T)(rn f p)i.
Proof. unfold Trace.target;do 9(destruct i;[reflexivity|]);destruct i;reflexivity. Qed.
Theorem open_port G e c v k a b i j x l d C s T fee Z (edge:Children.port k i j x l)(allowed:fee<=2^14)
 (world:Schema.world G e)(site:Walk.site G e c v k a b)(req:derives G(Request.inputs(t e)(e 1)c v))
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d C s T)))
 (use:forall J f,mv G J f->forall z u,
   let p:=rn f(SelectedNode.subtree k b i) in
   derives J(Request.stage(t(act f e))p z)->
   le J(it fee(rn f(t e 0)))z->le J(it fee z)(rn f(v 22))->
   derives J(Measured.data(Trace.target(t(act f e))(rn f(e 1))(rn f d)(rn f C)(rn f T)p)u)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(ch:=Child.at_typing_slot G e c v k a b i d C s T site world(and_left _ _ _ req)
   ltac:(destruct edge;cbn;lia)judgment).
 eapply(Stage.at_port _ _ _ _ _ _ _ _ _ _ _ fee Z edge allowed world site req).
 intros J f m z sched low high.
 pose proof(m _ ch)as has;rewrite Measured.moved in has.
 eapply(Measured.read _ _ _ has);intros I g u form picked.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (compose _ _ _ _ _ m u)(rn g z)form).
 - pose proof(u _ sched)as stg;rewrite Stage.stage_ren in stg.
   unfold Request.stage,Stage.pos,act,SourcePhases.typing_base,SourcePhases.comparison,SourcePhases.typing,SourcePhases.compare_base,SourcePhases.twice,SourceSlots.source,Schema.trace in stg|-*;cbn beta in stg|-*.
   rewrite !ArithmeticEquality.rename_term_comp in stg;exact stg.
 - pose proof(u _ low)as result;cbn[rename_formula]in result.
   rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in result;exact result.
 - pose proof(u _ high)as result;cbn[rename_formula]in result.
   rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in result;exact result.
 - unfold Measured.data,act in picked;rewrite !ArithmeticEquality.rename_term_comp in picked.
   cbn[Trace.target nth]in picked;exact picked.
Qed.
Print Assumptions open_port.
