(** Build the product site used by the function child of an application.
    Its two original Scope rows occur in the application clause. The
    classifier's size is witnessed by that function child's typing row. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require SortSites ScopedSorts.
From ManuscriptSourceCoherence Require UntaggedTotal UntaggedRows UntaggedView SubstituteState.
From ManuscriptUntaggedEquality Require Sites Midpoint.
From ManuscriptUntaggedErasure Require Window Total.
From ManuscriptSignedShift Require Allocated.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticScopeConstructors ArithmeticModelCarrier
 ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Lemma from_graph G e D X Q tag n t
 (raw:derives G(model D X(Succ D)))(tables:derives G(Sites.tables e))
 (match_width:e 0=UntaggedRows.width Q)(match_tags:e 1=tag)
 (scope:derives G(fact X(Succ D)Scope[n;t]))(graph:derives G(UntaggedRows.result Q tag t))
 (rw:derives G(Le(Window.width D(e 0))(e 2)))(sw:derives G(Le(Window.width D(e 0))(e 4))):
 derives G(ScopedSorts.choice e n t).
Proof.
 eapply UntaggedRows.view;[exact graph|]. intros J f m v ready;rewrite ScopedSorts.moved.
 pose proof(m _ raw)as dest;rewrite model_rename in dest. pose proof(m _ tables)as T;rewrite Sites.tables_ren in T.
 pose proof(m _ scope)as SC;rewrite fact_rename in SC.
 pose proof(m _ rw)as W;pose proof(m _ sw)as S';cbn[rename_formula]in W,S';rewrite Total.width_ren in W,S'.
 pose proof(and_left _ _ _ ready)as tagrow. rewrite <-SubstituteState.width_ren,<-match_width,<-match_tags in tagrow.
 eapply SortSites.at_model;[exact dest|exact T|exact SC|exact tagrow|exact W|exact S'].
Qed.
Theorem from_parts G Q O tag W R S H n x y (e:=Midpoint.sites Q tag W R S H)
 (old:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (rw:derives G(Le(it 768 Q)W))(sw:derives G(Le(it 768 Q)S))
 (written:derives G(Le(pi x y)Q))
 (domain:derives G(fact O(Succ Q)Scope[n;x]))(body:derives G(fact O(Succ Q)Scope[Succ n;y])):
 derives G(ScopedSorts.choice e n(pi x y)).
Proof.
 pose(tags:=and_left _ _ _ tables).
 pose(full:=UntaggedTotal.children G Q tag DegreeProgram.pi x y ltac:(cbn;auto)tags written
  (UntaggedTotal.from_scope _ _ _ _ _ _ old tags domain)(UntaggedTotal.from_scope _ _ _ _ _ _ old tags body)).
 pose(inc:=transitive _ _ _ _(successor_right _ _ _(reflexive G Q))(ArithmeticTermTowerBounds.increasing 128 G(Succ Q))).
 pose(pre:=SortSites.storage G Q).
 pose(w:=transitive _ _ _ _ pre rw). pose(s:=transitive _ _ _ _ pre sw).
 pose(addr:=SortSites.address G Q n(pi x y)(successor_right _ _ _(Payment.within _ _ _ _ _ 0 domain))written).
 eapply(Allocated.raw_table G(SortSites.aux Q));intros J f m X _ raw;rewrite ScopedSorts.moved.
 pose proof(m _ old)as M;rewrite model_rename in M. pose proof(m _ tables)as tab;rewrite Sites.tables_ren in tab.
 pose proof(m _ domain)as d;pose proof(m _ body)as b;rewrite fact_rename in d,b.
 pose(copy:=ArithmeticModelCarrier.original_fact J (rn f Q) (rn f(SortSites.aux Q)) (rn f O) X Scope).
 pose proof(m _ addr)as pay;cbn[rename_formula]in pay;rewrite ArithmeticCallSyntax.invoke_rename in pay.
 cbn[map]in pay;rewrite ArithmeticBinaryConstructors.binary_rename in pay.
 pose(sc:=ArithmeticScopeConstructors.node J ArithmeticBinaryConstructors.PiNode _ X (rn f n)(rn f x)(rn f y)raw
 (copy _ (m _ inc) M raw d)(copy _ (m _ inc) M raw b)pay).
 pose proof(m _ w)as W';pose proof(m _ s)as S';cbn[rename_formula]in W',S';rewrite Total.width_ren in W',S'.
 pose proof(m _ full)as G';rewrite UntaggedRows.result_ren in G'.
 change(derives J(UntaggedRows.result(rn f Q)(rn f tag)(rn f(pi x y))))in G'.
 rewrite ArithmeticBinaryConstructors.binary_rename in G'|-*.
 eapply from_graph;[exact raw|exact tab| |reflexivity|exact sc|exact G'|exact W'|exact S'].
 change(rn f(UntaggedRows.width Q)=UntaggedRows.width(rn f Q));apply SubstituteState.width_ren.
Qed.
Print Assumptions from_parts.
