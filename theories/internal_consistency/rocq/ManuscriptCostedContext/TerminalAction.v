(** Recover the terminal step service from an action in independent scratch
    tables. Only the raw terms and the structural price survive each edge. *)
From Stdlib Require Import List.
From ManuscriptCostedContext Require Import FixedStep.
From ManuscriptCostedContext Require Scratch BoundedPair Quadratic.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptObserverWindow Require AcceptedWindow CostWindow TreeWindow.
From ManuscriptCostedTerminal Require MeasuredStep MeasuredStages MeasuredEndpoint MarkerCost.
From ManuscriptArithmeticTerminal Require FreshTest SortObservation MarkerPrice.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticTransport Require TraceActions StepWitnesses ObserverTable ObservationGrid FreshContradiction.
From ManuscriptArithmeticTyping Require HeadFacts StoppedHead GradeInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticClauseFormula ArithmeticQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation move:=CostProgram.mv.
Local Abbreviation choose:=TraceActions.choose.
Local Abbreviation price:=ArithmeticEnvelope.price.
Local Abbreviation scale:=ArithmeticEnvelope.scale.
Local Abbreviation ceiling:=MeasuredStages.ceiling.
Local Abbreviation probe:=SortObservation.probe.
Local Abbreviation a0:=FreshTest.selected.
Local Abbreviation E0:=FreshTest.world.
Local Abbreviation params:=MeasuredEndpoint.params.
Definition exterior m X V:=Add m(Add X V).
Local Abbreviation scratch m X V N:= (Scratch.observer(exterior m X V)N).
Lemma scratch_ren m X V N f:rn f(scratch m X V N)=scratch(rn f m)(rn f X)(rn f V)(rn f N).
Proof. unfold Scratch.observer,AcceptedWindow.observation_width,TreeWindow.width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma window_ren m V M f:rn f(observer m V M)=observer(rn f m)(rn f V)(rn f M).
Proof. unfold observer;cbn[rn];rewrite MarkerPrice.price_ren;unfold AcceptedWindow.observation_width,TreeWindow.width;
 rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma costs_ren M f:rn f(costs M)=costs(rn f M).
Proof. unfold costs;cbn[rn];
 rewrite MeasuredEndpoint.fee_ren;reflexivity. Qed.
Lemma output_ren X O Y K t p k f:rename_formula f(MeasuredStep.output(params X O Y K)t p k)=
 MeasuredStep.output(params(rn f X)(rn f O)(rn f Y)(rn f K))(rn f t)(rn f p)(rn f k).
Proof. rewrite MeasuredStep.out_ren;unfold MeasuredStep.output,MeasuredStages.pair_rows,ObservationGrid.map_terms,params;reflexivity. Qed.
Lemma scratch_cost_ren f N:rn f(Scratch.costs N)=Scratch.costs(rn f N). Proof. reflexivity. Qed.
Lemma ceiling_ren f M:rn f(ceiling M)=ceiling(rn f M). Proof. reflexivity. Qed.
Lemma choose_ren f b x y:rn f(choose b x y)=choose b(rn f x)(rn f y). Proof. destruct b;reflexivity. Qed.
Lemma probe_ren f:rn f probe=probe. Proof. reflexivity. Qed.
Lemma world_ren f:rn f E0=E0. Proof. reflexivity. Qed.
Lemma index_ren f:rn f a0=a0. Proof. reflexivity. Qed.
Lemma with_models G X Y R m Z (go:forall J f O K,move G J f->
 derives J(ObservationProgram.model(rn f X)(rn f R)(rn f m)O)->derives J(CostProgram.model(rn f Y)K)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ObservationProgram.build_table G X R m)|].
 match goal with |-derives ?J _=>pose proof(CostProgram.build J(sh Y)) as c end.
 eapply ex_elim;[exact c|]. unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go _ (fun i=>S(S i))(Var 1)(Var 0)).
 - intros A P;rewrite <-(ArithmeticDomainSyntax.rename_formula_comp A S S);apply under,renaming,under,renaming,P.
 - apply under. match goal with |-derives (map _ (?P::?rest)) _=>pose proof(renaming _ _ S(and_right _ _ _(here rest P))) as p end.
   rewrite ArgumentSelection.model_rename in p;unfold sh in p;cbn[rn] in p;rewrite !rename_term_comp in p;exact p.
 - rewrite <-(rename_term_comp Y S S);eapply and_right;apply here.
Qed.
(** This is the type of the contextual-witness induction at an arbitrary
    query. Its output may be in tables larger than the permanent receiver. *)
Definition contextual_action:=forall G W R V H X O Y K N S T n e x y (b:bool) a E q d p k,
 derives G(model W R(Succ W))->derives G(TypingProgram.model V R(Succ W)H)->
 derives G(ObservationProgram.model X R(Succ W)O)->derives G(CostProgram.model Y K)->
 derives G(ObservationProgram.model(scratch(Succ W)X V N)R(Succ W)S)->derives G(CostProgram.model(Scratch.costs N)T)->
 derives G(fact H(Succ V) Context[n;e;x;y])->derives G(accepted X O Y K true a E(choose b x y)q d p k)->
 derives G(Le k N)->derives G(BoundedPair.result(scratch(Succ W)X V N)S(Scratch.costs N)T true a E(choose b y x)q p k).
Section Action.
Variable transform:contextual_action.
Local Ltac carry mv h:=let p:=fresh in pose proof(mv _ h) as p;clear h;rename p into h;
 repeat first[rewrite TypingViews.model_ren in h|rewrite ArithmeticCheckerFacts.model_rename in h|
 rewrite ArgumentSelection.model_rename in h|rewrite CostProgram.model_ren in h|rewrite BoundedPair.accepted_ren in h|
 rewrite fact_rename in h|rewrite window_ren in h|rewrite costs_ren in h|rewrite scratch_ren in h|rewrite scratch_cost_ren in h|rewrite ceiling_ren in h|rewrite choose_ren in h].
Local Opaque observer costs Scratch.observer Scratch.costs.
Lemma edge G W R V H M O K n e x y b d p k
 (raw:derives G(model W R(Succ W)))(syntax:derives G(TypingProgram.model V R(Succ W)H))
 (source:derives G(ObservationProgram.model(observer(Succ W)V M)R(Succ W)O))(cost:derives G(CostProgram.model(costs M)K))
 (step:derives G(fact H(Succ V) Context[n;e;x;y]))(limit:derives G(Le(scale k)(ceiling M)))
 (P:derives G(accepted(observer(Succ W)V M)O(costs M)K true a0 E0(choose b x y)probe d p k)):
 derives G(MeasuredStep.output(params(observer(Succ W)V M)O(costs M)K)(choose b y x)p k).
Proof.
 pose (X:=observer(Succ W)V M).
 pose proof(StepWitnesses.endpoints _ _ _ _ _ _ _ b step) as tbound.
 eapply(with_models G (scratch(Succ W)X V(ceiling M))(Scratch.costs(ceiling M)) R (Succ W)).
 intros J f S T lift obs wt;unfold X in obs;rewrite scratch_ren,window_ren,ceiling_ren in obs;rewrite scratch_cost_ren,ceiling_ren in wt.
 carry lift raw;carry lift syntax;carry lift source;carry lift cost;carry lift step;carry lift P.
 pose proof(lift _ limit) as B;pose proof(lift _ tbound) as tB.
 rewrite output_ren,window_ren,costs_ren.
 pose proof(transform J (rn f W)(rn f R)(rn f V)(rn f H) _ _ _ _ (ceiling(rn f M)) S T
  (rn f n)(rn f e)(rn f x)(rn f y)b a0 E0 probe (rn f d)(rn f p)(rn f k)
  raw syntax source cost obs wt step ltac:(exact P)
  ltac:(eapply transitive;[apply Quadratic.unscale|exact B])) as got.
 eapply BoundedPair.view;[exact got|]. intros L g d' h next row cap;rewrite output_ren,window_ren,costs_ren.
 carry next source;carry next cost;carry next obs;carry next wt.
 pose proof(next _ B) as B2;pose proof(next _ tB) as tB2.
 rewrite scratch_ren,window_ren,scratch_cost_ren,ceiling_ren,probe_ren,world_ren,index_ren,choose_ren in row.
 cbn[rename_formula] in B2,tB2;rewrite !ceiling_ren in B2;rewrite !choose_ren in tB2|-*.
 exact(FixedStep.receive L (rn g(rn f R))(Succ(rn g(rn f W)))(rn g(rn f V))(rn g(rn f M))
 (rn g(rn f O))(rn g(rn f K)) _ _ _ _ _ d' (rn g(rn f p)) h (rn g(rn f k)) obs wt source cost tB2 B2 cap row).
Qed.
Lemma introduce G X O Y K V H M
 (take:forall J f n e x y d p k b,move G J f->
 derives J(fact(rn f H)(Succ(rn f V)) Context[n;e;x;y])->derives J(Le(scale k)(ceiling(rn f M)))->
 derives J(accepted(rn f X)(rn f O)(rn f Y)(rn f K)true a0 E0(choose b x y)probe d p k)->
 derives J(MeasuredStep.output(params(rn f X)(rn f O)(rn f Y)(rn f K))(choose b y x)p k)):
 derives G(MeasuredStep.service(params X O Y K)V H M).
Proof.
 apply ObserverTable.close_all,imp_intro,imp_intro,and_intro;apply imp_intro.
 - eapply(take _ (fun i=>7+i)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)false);
   [intros A D;do 3 apply under;exact(ObserverTable.push 7 _ _ D)|do 2 apply under;apply here|apply under,here|apply here].
 - eapply(take _ (fun i=>7+i)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)true);
   [intros A D;do 3 apply under;exact(ObserverTable.push 7 _ _ D)|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem service G W R V H M O K (raw:derives G(model W R(Succ W)))(syntax:derives G(TypingProgram.model V R(Succ W)H))
 (source:derives G(ObservationProgram.model(observer(Succ W)V M)R(Succ W)O))(cost:derives G(CostProgram.model(costs M)K)):
 derives G(MeasuredStep.service(params(observer(Succ W)V M)O(costs M)K)V H M).
Proof.
 apply introduce;intros J f n e x y d p k b lift step bound P;rewrite window_ren,costs_ren in P|-*.
 carry lift raw;carry lift syntax;carry lift source;carry lift cost.
 exact(edge J (rn f W)(rn f R)(rn f V)(rn f H)(rn f M)(rn f O)(rn f K)n e x y b d p k raw syntax source cost step bound P).
Qed.
Lemma bind_models G W R V H M X Y (take:forall J f O K,move G J f->
 derives J(ObservationProgram.model(rn f X)(rn f R)(Succ(rn f W))O)->derives J(CostProgram.model(rn f Y)K)->
 derives J(MeasuredStep.service(params(rn f X)O(rn f Y)K)(rn f V)(rn f H)(rn f M))):
 derives G(MeasuredEndpoint.for_models W R V H M X Y).
Proof.
 apply ObserverTable.close_all,imp_intro,imp_intro;eapply(take _ (fun i=>2+i)(Var 1)(Var 0));
 [intros A D;do 2 apply under;exact(ObserverTable.push 2 _ _ D)|apply under,here|apply here].
Qed.
Lemma for_models G W R V H M (raw:derives G(model W R(Succ W)))(syntax:derives G(TypingProgram.model V R(Succ W)H)):
 derives G(MeasuredEndpoint.for_models W R V H M (observer(Succ W)V M)(costs M)).
Proof.
 apply bind_models;intros J f O K lift obs wt;rewrite window_ren in obs;rewrite costs_ren in wt.
 rewrite window_ren,costs_ren;carry lift raw;carry lift syntax.
 exact(service J (rn f W)(rn f R)(rn f V)(rn f H)(rn f M)O K raw syntax obs wt).
Qed.
Local Transparent observer costs.
Theorem exclude G W R V H M c t (raw:derives G(model W R(Succ W)))(syntax:derives G(TypingProgram.model V R(Succ W)H))
 (index:derives G(fact R(Succ W) Natural[nc 0;Zero]))(query_room:derives G(Le FreshContradiction.query V))
 (typing:derives G(GradeInduction.typed V H (Succ Zero) HeadFacts.probe_types HeadFacts.probe_grades c t FreshTest.var0 Zero))
 (normal:derives G(StoppedHead.stopped V H t))(bound:derives G(Le c M)):derives G Bot.
Proof.
 eapply(MeasuredEndpoint.exclude G W R V H M (observer(Succ W)V M)(costs M)c t);
 [exact syntax|exact raw|exact index|exact query_room|unfold observer;apply ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.extend_right|
 unfold costs;apply ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.extend_right|exact(for_models _ _ _ _ _ _ raw syntax)|exact typing|exact normal|exact bound].
Qed.
End Action.
Print Assumptions exclude.
