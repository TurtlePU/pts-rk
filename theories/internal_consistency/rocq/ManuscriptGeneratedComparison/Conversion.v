(** A regenerated conversion can cite its equality child by certified height.
    Source and comparison use the same tower segment and the same fixed
    zero-tag sites. Move the earlier packet to the literal comparison digit. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require Endpoint Resources.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptSourceStageTyping Require ComparisonQuery ConversionPair.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows PhysicalPremise SourceAmbient SourceDigit SmallReceiver PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticWorkerBodyEnvironment ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticHornProofs ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticTreeCodes ArithmeticTypedSourceApplicationRules ArithmeticSourcePremiseInduction ArithmeticCallBounds ArithmeticCallSyntax ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation pay:=SmallReceiver.budget.
Definition index (e:nat->term) r:=ComparisonQuery.pos(Occurrence.position e(e 8))r.
Definition target (e:nat->term) r z:=digit(e 14)(e 13)(index e r)z.
Lemma ordered G e h r (within:derives G(Le h(e 8))):derives G(Le(Occurrence.position e h)(index e r)).
Proof. eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone;exact within|].
 apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma index_ren e r f:rn f(index e r)=index(act f e)(rn f r).
Proof. unfold index,ComparisonQuery.pos,Occurrence.position;cbn[rn];rewrite PriorOccurrence.pos_ren,ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma selected_ren e r z f:rename_formula f(target e r z)=target(act f e)(rn f r)(rn f z).
Proof. unfold target;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,index_ren;reflexivity. Qed.
Theorem from_equality G e p h d D x y A n r z
 (env:derives G(Resources.data e))(row:derives G(ArithmeticSourcePremiseInduction.source e p(ej d D x y A)))
 (height:derives G(Depth.tree(e 18)(e 19)p h))(fits:derives G(Le h(e 8)))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (inside:derives G(Le(index e r)(e 11)))(current:derives G(target e r z)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 apply(Endpoint.at_height G e p h d D x y A n _ env row height fits num).
 intros J f before m _ selected edge;rewrite PhysicalPremise.packet_ren.
 pose proof(m _ env)as E;rewrite Resources.data_ren in E.
 pose proof(m _ current)as D';rewrite selected_ren in D'.
 pose proof(m _ inside)as I;cbn[rename_formula]in I;rewrite index_ren in I.
 eapply PriorOccurrence.widen;[exact edge|].
 exact(ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ (Resources.tower _ _ E)
 (ordered J(act f e)(rn f h)(rn f r)(m _ fits))I selected D').
Qed.
Lemma six_bound G e r z (env:derives G(Resources.data e))(inside:derives G(Le(index e r)(e 11)))(current:derives G(target e r z)):
 derives G(Le(e 5)z).
Proof.
 pose(initial:=and_right _ _ _(Resources.fixed _ _ env)).
 pose(room:=and_right _ _ _ initial).
 pose(from_seed:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ (Resources.tower _ _ env)
 (ordered G e Zero r(zero _ _))inside(and_left _ _ _ initial)current).
 exact(transitive _ _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ room))))from_seed).
Qed.
Theorem from_parent G e j key typing equality h d D x y A n r z
 (env:derives G(Resources.data e))
 (node:derives G(Depth.tree(e 18)(e 19)
  (ArithmeticTreeCodes.pair_term j(ArithmeticTreeCodes.pair_term key(codes[typing;equality])))h))
 (fits:derives G(Le h(e 8)))(row:derives G(ArithmeticSourcePremiseInduction.source e equality(ej d D x y A)))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (inside:derives G(Le(index e r)(e 11)))(current:derives G(target e r z)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 pose(md:=Resources.depth _ _ env).
 pose(children:=DepthView.forest_of_node _ _ _ _ _ _ _ md node).
 pose(below:=DepthView.child G(e 18)(e 19)[typing;equality]1 equality h eq_refl md children).
 eapply ex_elim;[exact below|].
 match goal with |-derives (?B::?C) _=>
  assert(m:mv G (B::C) S)by(intros F v;apply under,renaming,v);
  pose(w:=and_right _ _ _ (here C B)) end.
 unfold shift_formula;rewrite PhysicalPremise.packet_ren.
 pose proof(m _ env)as E;rewrite Resources.data_ren in E.
 pose proof(m _ row)as tree;unfold ArithmeticSourcePremiseInduction.source in tree;
 rewrite fact_rename in tree;cbn[map]in tree;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tree.
 pose proof(m _ num)as N;rewrite fact_rename in N.
 pose proof(m _ current)as digit';rewrite selected_ren in digit'.
 pose proof(m _ inside)as I;cbn[rename_formula]in I;rewrite index_ren in I.
 eapply(from_equality _ (act S e) _ (Var 0));[exact E|exact tree|exact(and_right _ _ _ w)|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(and_left _ _ _ w)|exact(m _ fits)]|exact N|exact I|exact digit'].
Qed.
Section Rule.
Variables (G:list formula)(e a b:nat->term)(j key typing equality h r z:term).
Context (env:derives G(Resources.data e))(inside:derives G(Le(index e r)(e 11)))(current:derives G(target e r z))
 (guards:derives G(FormationSites.premises(e 0)(e 1)ArithmeticCheckerRules.rule_conversion a))
 (row:derives G(ArithmeticSourcePremiseInduction.source e equality(ej(a 0)(a 1)(a 5)(a 6)(unary TSort(a 7)))))
 (node:derives G(Depth.tree(e 18)(e 19)
  (ArithmeticTreeCodes.pair_term j(ArithmeticTreeCodes.pair_term key(codes[typing;equality])))h))(fits:derives G(Le h(e 8))).
Local Lemma number:derives G(fact(e 1)(Succ(e 0))Natural[a 0;a 2]).
Proof. unfold FormationSites.premises in guards.
 cbn[ArithmeticCheckerRules.rule_conversion ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values]in guards;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map]in guards.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in guards;exact(and_left _ _ _ guards).
Qed.
Let envrows:=Resources.fixed _ _ env.
Let fixed:=and_left _ _ _(and_left _ _ _ envrows).
Let room:=and_right _ _ _(and_right _ _ _ envrows).
Let edge:=from_parent G e j key typing equality h (a 0)(a 1)(a 5)(a 6)(unary TSort(a 7))(a 2)r z env node fits row number inside current.
Theorem right t T (child:derives G(ComparisonQuery.output(sites e)z(a 2)T(a 5)t(b 9))):
 derives G(ComparisonQuery.output(sites e)(pay z)(a 2)T(a 6)t(SubjectTags.data SubjectTags.conversion_case b)).
Proof. exact(ConversionPair.right G (e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)z z a b
 (Resources.original _ _ env)fixed(and_left _ _ _ room)(and_left _ _ _(and_right _ _ _ room))
 (six_bound _ _ _ _ env inside current)(reflexive _ _)guards edge t T child). Qed.
Theorem left t U (child:derives G(ComparisonQuery.output(sites e)z(a 2)(a 5)U(b 9)t)):
 derives G(ComparisonQuery.output(sites e)(pay(pay z))(a 2)(a 6)U(SubjectTags.data SubjectTags.conversion_case b)t).
Proof. exact(ConversionPair.left G (e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)z z a b
 (Resources.original _ _ env)fixed(and_left _ _ _ room)(and_left _ _ _(and_right _ _ _ room))
 (six_bound _ _ _ _ env inside current)(reflexive _ _)guards edge t U child). Qed.
End Rule.
Print Assumptions from_equality.
Print Assumptions from_parent.
Print Assumptions right.
Print Assumptions left.
