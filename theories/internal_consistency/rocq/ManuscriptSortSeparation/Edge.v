(** Move the selected ground observation across one written edge and copy
    its measured result back into the same two permanent tables. *)
From Stdlib Require Import List.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection ArithmeticEnvelope.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptCostedContext Require Import TerminalAction FixedStep BoundedPair Scratch Quadratic.
From ManuscriptCostedTerminal Require MeasuredStages CostRows.
From ManuscriptObserverWindow Require Import AcceptedWindow.
From ManuscriptArithmeticTransport Require Import TraceActions StepWitnesses.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ObserverContextWalk Require Checked.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ceiling:=MeasuredStages.ceiling.
Local Abbreviation scale:=ArithmeticEnvelope.scale. Local Abbreviation choose:=TraceActions.choose.
Definition world:=atom GEmpty. Definition token:=atom NZero. Definition one:=Succ Zero.
Definition start a:=invoke Tree[a;world;unary TSort a;token;atom CSort].
Definition extent m V a:=Add m(Add a(Add world V)).
Definition observer m V M a:=Add(start a)(AcceptedWindow.observation_width(extent m V a)(FixedStep.limit M)).
Definition costs M:=Add(CostRows.reserve CostRows.sort0)(AcceptedWindow.cost_width(FixedStep.limit M)).
Definition params X O Y K a i:=nth i[X;O;Y;K;a;world;token;one]Zero.
Lemma observer_ren m V M a f:rn f(observer m V M a)=observer(rn f m)(rn f V)(rn f M)(rn f a).
Proof. unfold observer,start,AcceptedWindow.observation_width,TreeWindow.width;cbn [rn];rewrite ArithmeticCallSyntax.invoke_rename,
 ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma costs_ren M f:rn f(costs M)=costs(rn f M). Proof. reflexivity. Qed.
Lemma fields G m V a t (T:derives G(Le t V)):Rows.fits G(extent m V a)[m;a;world;t].
Proof. unfold extent;cbn [Rows.fits];repeat split;first[exact tt|apply ArithmeticAdditionCancellation.extend_right|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]|
 eapply transitive;[exact T|eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]]]. Qed.
Local Abbreviation X W V M a:=(observer(Succ W)V M a).
Local Abbreviation N M:=(ceiling M).
Local Abbreviation sx W V X M:=(Scratch.observer(TerminalAction.exterior(Succ W)X V)(N M)).
Local Ltac normalize h:=repeat first[rewrite TypingViews.model_ren in h|rewrite ArithmeticCheckerFacts.model_rename in h|
 rewrite ArgumentSelection.model_rename in h|rewrite CostProgram.model_ren in h|rewrite BoundedPair.accepted_ren in h|
 rewrite fact_rename in h|rewrite observer_ren in h|rewrite costs_ren in h|rewrite TerminalAction.scratch_ren in h|
 rewrite TerminalAction.scratch_cost_ren in h|rewrite TerminalAction.ceiling_ren in h|rewrite TerminalAction.choose_ren in h].
Local Ltac carry mv h:=let d:=fresh in pose proof(mv _ h)as d;clear h;rename d into h;normalize h.
Lemma observer_room G m V M a:derives G(Le(AcceptedWindow.observation_width(extent m V a)(FixedStep.limit M))(observer m V M a)).
Proof. apply ArithmeticDigitBounds.extend_left. Qed.
Lemma cost_room G M:derives G(Le(AcceptedWindow.cost_width(FixedStep.limit M))(costs M)).
Proof. apply ArithmeticDigitBounds.extend_left. Qed.
Local Opaque observer costs Scratch.observer Scratch.costs.
Theorem step G W R V H M a O K n e x y b d k
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (obs:derives G(ObservationProgram.model(X W V M a)R(Succ W)O))(cost:derives G(CostProgram.model(costs M)K))
 (edge:derives G(fact H(Succ V) Context[n;e;x;y]))(budget:derives G(Le(scale k)(ceiling M)))
 (old:derives G(accepted(X W V M a)O(costs M)K true a world(choose b x y)token d one k)):
 derives G(BoundedPair.result(X W V M a)O(costs M)K true a world(choose b y x)token one k).
Proof.
 eapply(TerminalAction.with_models G (sx W V (X W V M a) M)(Scratch.costs(N M))R(Succ W)).
 intros J f S T mv sm cm;normalize sm;normalize cm.
 carry mv raw;carry mv six;carry mv obs;carry mv cost;carry mv edge;carry mv old;carry mv budget.
 rewrite BoundedPair.result_ren,observer_ren,costs_ren,TerminalAction.choose_ren.
 pose proof(Checked.contextual_action J (rn f W)(rn f R)(rn f V)(rn f H) _ _ _ _ (N(rn f M)) S T
    (rn f n)(rn f e)(rn f x)(rn f y)b(rn f a) world token(rn f d)one(rn f k)
    raw six obs cost sm cm edge old ltac:(eapply transitive;[apply Quadratic.unscale|exact budget]))as got.
 eapply BoundedPair.view;[exact got|]. intros L g d2 h next pair bound.
 carry next obs;carry next cost;carry next sm;carry next cm;carry next edge;carry next budget. normalize pair.
 rewrite BoundedPair.result_ren,observer_ren,costs_ren,TerminalAction.choose_ren.
 eapply BoundedPair.put;[|exact bound].
 eapply(AcceptedWindow.copy _ _ _ _ _ _ _ _ _ _ _ (extent(Succ(rn g(rn f W)))(rn g(rn f V))(rn g(rn f a)))(FixedStep.limit(rn g(rn f M))));
 [exact sm|exact cm|exact obs|exact cost|apply fields;exact(StepWitnesses.endpoints _ _ _ _ _ _ _ b edge)|
 eapply FixedStep.price_fits;[exact budget|exact bound]|apply observer_room|apply cost_room|exact pair].
Qed.
Print Assumptions step.
