(** A finite grid at depth M transfers the selected observation through
    every signed equality certificate of code at most M. *)
From Stdlib Require Import List.
From ManuscriptSortSeparation Require Import Stages Edge.
From ManuscriptArithmeticTransport Require Import TraceActions ObservationGrid ObserverTable EqualityTransport StepWitnesses.
From ManuscriptCostedTerminal Require MeasuredStep MeasuredStages.
From ManuscriptCostedContext Require BoundedPair TerminalAction.
From ManuscriptObservationCost Require CostProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection ArithmeticEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticQuantifierBlocks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(map_terms(rn f)).
Local Abbreviation env:=(nat->term). Local Abbreviation choose:=TraceActions.choose.
Definition bank (e:env):=Edge.params(Edge.observer(Succ(e 0))(e 2)(e 4)(e 5))(e 6)(Edge.costs(e 4))(e 7)(e 5).
Definition models (e:env):=And(model(e 0)(e 1)(Succ(e 0)))(And(TypingProgram.model(e 2)(e 1)(Succ(e 0))(e 3))
 (And(ObservationProgram.model(Edge.observer(Succ(e 0))(e 2)(e 4)(e 5))(e 1)(Succ(e 0))(e 6))
 (CostProgram.model(Edge.costs(e 4))(e 7)))).
Definition grid (e:env) F:=represents Stages.predicate(bank e)(e 2)(e 4)F.
Lemma bank_ren e f i:rn f(bank e i)=bank(act f e)i.
Proof. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];cbn [bank Edge.params nth];first [apply Edge.observer_ren|apply Edge.costs_ren|reflexivity|destruct i;reflexivity]. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,TypingViews.model_ren,
 ArgumentSelection.model_rename,CostProgram.model_ren,Edge.observer_ren,Edge.costs_ren;reflexivity. Qed.
Lemma seen_ren e j t f:rename_formula f(Stages.seen(bank e)j t)=Stages.seen(bank(act f e))(rn f j)(rn f t).
Proof. rewrite Stages.seen_ren;apply Stages.seen_ext;apply bank_ren. Qed.
Lemma grid_ren e F f:rename_formula f(grid e F)=grid(act f e)(rn f F).
Proof. unfold grid;rewrite represents_ren;unfold represents;f_equal;unfold shape;apply entry_ext;intro k;unfold map_terms;rewrite bank_ren;reflexivity. Qed.
Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in take r].
Lemma spend G (e:env) n c x y b j (md:derives G(models e))(step:derives G(fact(e 3)(Succ(e 2))Context[n;c;x;y]))
 (pos:derives G(Le(Succ Zero)c))(limit:derives G(Le(Add j c)(e 4)))(D:derives G(Stages.seen(bank e)j(choose b x y))):
 derives G(Stages.seen(bank e)(Add j c)(choose b y x)).
Proof.
 eapply Stages.view;[exact D|];intros J f d k mv old paid;rewrite seen_ren,TerminalAction.choose_ren;cbn [rn].
 pose proof(mv _ md)as models1;rewrite models_ren in models1.
 pose proof(mv _ step)as edge;rewrite fact_rename in edge.
 assert (jM:derives J(Le(rn f j)(rn f(e 4))))by(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(mv _ limit)]).
 assert (extra:derives J(Le(Succ(rn f j))(Add(rn f j)(rn f c)))) by
 (eapply ArithmeticOrderDeductions.left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone;exact(mv _ pos)]).
 unfold Stages.row,map_terms in old;repeat rewrite bank_ren in old;rewrite TerminalAction.choose_ren in old.
 pose proof(Edge.step J (rn f(e 0))(rn f(e 1))(rn f(e 2))(rn f(e 3))(rn f(e 4))(rn f(e 5))(rn f(e 6))(rn f(e 7))
  (rn f n)(rn f c)(rn f x)(rn f y)b d k ltac:(take models1)ltac:(take models1)ltac:(take models1)ltac:(take models1)edge
  (transitive _ _ _ _ paid (MeasuredStages.ceiling_order _ _ _ jM))old)as got.
 eapply Stages.grow;[exact extra|]. eapply BoundedPair.view;[exact got|].
 intros L g w h lift row bound;rewrite seen_ren,TerminalAction.choose_ren.
 rewrite Edge.observer_ren,Edge.costs_ren,TerminalAction.choose_ren in row.
 eapply Stages.put;[exact row|exact(MeasuredStages.advance _ _ _ _ (lift _ paid) bound)].
Qed.
Lemma action G (e:env) F n c x y (md:derives G(models e))(tab:derives G(grid e F))
 (edge:derives G(fact(e 3)(Succ(e 2))Context[n;c;x;y])):derives G(TraceActions.action F(e 4)c x y).
Proof.
 assert(pos:derives G(Le(Succ Zero)c))by(eapply(MeasuredStep.positive_code _ _ (e 1)(Succ(e 0)));[take md|exact edge]).
 apply TraceActions.introduce;intros J f j b mv room start.
 pose proof(mv _ tab)as T;rewrite grid_ren in T.
 pose proof(mv _ md)as M;rewrite models_ren in M.
 pose proof(mv _ edge)as E;rewrite fact_rename in E.
 pose proof(ObservationGrid.read _ _ _ _ _ _ _ _ T start)as r.
 eapply ObservationGrid.write;[exact T|exact room|exact(StepWitnesses.endpoints _ _ _ _ _ _ _ b E)|].
 apply(spend J (act f e)(rn f n)(rn f c)(rn f x)(rn f y)b j M E (mv _ pos) room);take r.
Qed.
Theorem steps G e F (md:derives G(models e))(tab:derives G(grid e F)):derives G(EqualityTransport.steps(e 2)(e 3)F(e 4)).
Proof.
 pose proof(ObserverTable.push 4 _ _ md)as m;pose proof(ObserverTable.push 4 _ _ tab)as t;unfold ArithmeticQuantifierBlocks.raise in m,t.
 rewrite models_ren in m;rewrite grid_ren in t;apply ObserverTable.close_all,imp_intro.
 eapply(action _ (act (fun i=>4+i)e));[apply under;exact m|apply under;exact t|apply here].
Qed.
