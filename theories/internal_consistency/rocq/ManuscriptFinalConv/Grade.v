(** Compare independently selected classifier grades against the universe
    printed on the physical equality child. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalConv Require Source.
From ManuscriptFinalSort Require Universe.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftComparison Require Same Recorded.
From ManuscriptShiftChoice Require Grade.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticModelCarrier ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation k:=SubjectTags.conversion_case.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Lemma at_side G t tags d C n A u g p x i (world:Agreement.trace G t tags)
 (depth:derives G(fact(t 1)(Succ(t 0))Natural[d;n]))
 (rank:derives G(fact(t 1)(Succ(t 0))Natural[u;g]))
 (budget:derives G(Le p(t 8)))(saved:derives G(Side.saved(t 0)(tj d C A(U u))p))
 (chosen:FormationChoice.selected G t tags d C A x i):derives G(Eq g i).
Proof.
 pose(on_trace:=Universe.on_trace _ _ _ _ (Agreement.entry _ _ _ world)saved).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ on_trace);intros J f q h m tree clock within.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tree.
 pose(first:=Recorded.ProofRow J(act f t)(rn f d)(rn f C)(rn f A)(U(rn f u))q h tree clock
    (transitive _ _ _ _ within(m _ budget))).
 destruct (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m chosen)as [c v marks height formed measured paid].
 pose(second:=Recorded.ProofRow J(act f t)(rn f d)(rn f C)(rn f A)(U v)c height(and_left _ _ _ formed)measured paid).
 pose proof(m _ depth)as dep;pose proof(m _ rank)as num;rewrite fact_rename in dep,num.
 exact(and_right _ _ _ (Same.ranks _ _ _ _ _ _ _ _ _ _ _ (Recorded.trace_move _ _ _ _ _ m world)
  dep first second num(and_left _ _ _(and_right _ _ _ formed)))).
Qed.
Theorem both G e c v a b l gl r gr
 (world:Schema.world G e)(inputs:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v k a b)
 (left:FormationChoice.selected G(t e)(e 1)(a 0)(a 1)(a 5)l gl)
 (right:FormationChoice.selected G(t e)(e 1)(a 0)(a 1)(a 6)r gr):
 derives G(And(Eq gl(a 8))(Eq gr(a 8))).
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(frame:=and_left _ _ _ entry).
 pose(width:=Formation.original_width _ _ _ frame(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(t e 20)(t e 0)(t e 21)(t e 1)op xs width
  (and_left _ _ _ frame)(Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry)))).
 pose proof(SelectedNode.premises site)as guard.
 unfold FormationSites.premises in guard.
 cbv beta iota zeta delta [ManuscriptComparisonNodes.ClauseView.clause ArithmeticCheckerRules.rule_conversion
  ArithmeticHornProofs.premises ArithmeticCheckerProgram.make ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map]in guard.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in guard.
 pose(depth:=copy _ _ (and_left _ _ _ guard)).
 pose(rank:=copy _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ guard))))))).
 pose(sides:=Source.sides _ _ _ _ _ _ world inputs site).
 pose(cap:=Source.cap _ _ _ _ _ _ world inputs site).
 apply and_intro;apply symmetry.
 - exact(at_side _ _ _ _ _ _ _ _ _ _ _ _ world depth rank cap(and_left _ _ _ sides)left).
 - exact(at_side _ _ _ _ _ _ _ _ _ _ _ _ world depth rank cap(and_right _ _ _ sides)right).
Qed.
Print Assumptions both.
