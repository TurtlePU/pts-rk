(** Build a sort site directly from its source numeral. Its Scope query
    is installed in a private original table, so it costs no row in the
    original occurrence checker. Both erased endpoints use the fixed site
    tables allocated in the source-equation phase. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require ScopedSorts.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require UntaggedRows UntaggedView.
From ManuscriptUntaggedEquality Require Sites Midpoint.
From ManuscriptUntaggedErasure Require Window Erasure Total.
From ManuscriptSignedShift Require Allocated.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticModelCarrier ArithmeticScopeConstructors ArithmeticTermTowerBounds
 ArithmeticArgumentPruning ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation U:=TypingProgram.sort.
Definition aux Q:=it 128 (Succ Q).
Lemma address G Q n t (N:derives G(Le n(Succ Q)))(T:derives G(Le t Q)):
 derives G(Le(invoke Scope[n;t])(aux Q)).
Proof.
 pose(a:=fun j=>nth j[n;t]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound (invoke Scope[Var 0;Var 1]) G a(Succ Q)
   ltac:(intros [|[|j]];[exact N|apply successor_right;exact T|destruct j;apply zero]))as bill.
 rewrite ArithmeticCallSyntax.invoke_subst in bill.
 eapply transitive;[exact bill|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma storage G Q:derives G(Le(Window.width(aux Q)(UntaggedRows.width Q))(it 768 Q)).
Proof.
 change(derives G(Le(Window.width(aux Q)(UntaggedRows.width Q))(it(576+192)Q))).
 rewrite ArithmeticTermTowerBounds.iterate_add. apply Total.fixed_height.
 - pose proof(ArithmeticTermTowerBounds.expression_bound (aux(Var 0)) G (fun _=>Q) Q (fun _=>reflexive G Q))as bill.
   unfold aux in bill;rewrite ArithmeticTermTowerBounds.iterate_subst in bill.
   eapply transitive;[exact bill|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 - pose proof(ArithmeticTermTowerBounds.expression_bound (UntaggedRows.width(Var 0)) G(fun _=>Q) Q(fun _=>reflexive G Q))as bill.
   rewrite UntaggedRows.width_sub in bill. eapply transitive;[exact bill|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma at_model G e D X n t v (raw:derives G(model D X(Succ D)))(tables:derives G(Sites.tables e))
 (scope:derives G(fact X(Succ D)Scope[n;t]))
 (tag:derives G(Untagged.row(e 0)(e 1)t v))
 (rw:derives G(Le(Window.width D(e 0))(e 2)))(sw:derives G(Le(Window.width D(e 0))(e 4))):
 derives G(ScopedSorts.choice e n t).
Proof.
 pose(row:=Erasure.from_rows _ _ _ _ _ _ _ _ _ _ _ _ raw(and_left _ _ _ tables)
 (and_left _ _ _(and_right _ _ _ tables))(and_right _ _ _(and_right _ _ _ tables))rw sw scope tag).
 eapply Window.open_result;[exact row|]. intros J f m w B. rewrite ScopedSorts.moved.
 pose proof(m _ tag)as T;rewrite UntaggedView.row_ren in T.
 eapply ScopedSorts.put;apply and_intro;[exact T|].
 exact(and_intro _ _ _(and_left _ _ _ B)(and_left _ _ _(and_right _ _ _ B))).
Qed.
Theorem from_number G Q O tag W R S H n k i (e:=Midpoint.sites Q tag W R S H)
 (old:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (rw:derives G(Le(it 768 Q)W))(sw:derives G(Le(it 768 Q)S))
 (nd:derives G(Le n(Succ Q)))(written:derives G(Le(U k)Q))(number:derives G(fact O(Succ Q)Natural[k;i])):
 derives G(ScopedSorts.choice e n(U k)).
Proof.
 pose(tg:=and_left _ _ _(UntaggedRows.leaf_exact G Q tag DegreeProgram.universe k Zero ltac:(cbn;auto)(and_left _ _ _ tables)written)).
 pose(sx:=address _ _ _ _ nd written).
 pose(inc:=transitive _ _ _ _(successor_right _ _ _(reflexive G Q))(ArithmeticTermTowerBounds.increasing 128 G(Succ Q))).
 pose(pre:=storage G Q). pose(w:=transitive _ _ _ _ pre rw). pose(s:=transitive _ _ _ _ pre sw).
 eapply (Allocated.raw_table G(aux Q));intros J f m X _ raw;rewrite ScopedSorts.moved.
 pose proof(m _ old)as O';rewrite model_rename in O'. pose proof(m _ tables)as tab;rewrite Sites.tables_ren in tab.
 pose proof(m _ number)as N;rewrite fact_rename in N.
 pose proof(m _ tg)as T;rewrite UntaggedView.row_ren in T.
 pose proof(m _ sx)as pay;cbn[rename_formula]in pay;rewrite ArithmeticCallSyntax.invoke_rename in pay.
 pose(N':=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ inc) O' raw N).
 pose proof(m _ w)as W';pose proof(m _ s)as S';cbn[rename_formula]in W',S';rewrite Total.width_ren in W',S'.
 unfold U in pay;cbn[map]in pay;rewrite ArithmeticArgumentPruning.unary_rename in pay.
 pose(P:=ArithmeticScopeConstructors.leaf J false _ X (rn f n)(rn f k)(rn f i)raw N' (eq_reflexivity _ _)pay).
 unfold U;rewrite ArithmeticArgumentPruning.unary_rename.
 change(derives J(Untagged.row(rn f(UntaggedRows.width Q))(rn f tag)(rn f(U k))(rn f(U k))))in T.
 unfold U in T;rewrite ArithmeticArgumentPruning.unary_rename in T.
 eapply at_model;[exact raw|exact tab|exact P|exact T|exact W'|exact S'].
Qed.
Print Assumptions storage.
Print Assumptions from_number.
