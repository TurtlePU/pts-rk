(** Distinct symbolic universe codes cannot be joined by a written signed
    equality. The source code itself selects the ground observation. *)
From Stdlib Require Import List.
From ManuscriptSortSeparation Require Import Stages Edge Propagation.
From ManuscriptArithmeticTransport Require Import ObservationGrid EqualityTransport TraceActions.
From ManuscriptCostedTerminal Require Import CostRows MarkerCost MeasuredStages.
From ManuscriptCostedContext Require TerminalAction.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ManuscriptObservationCost Require CostProgram.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection ArithmeticEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticFactTransport ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticEquality ArithmeticDiscreteOrder
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticArgumentPruning ArithmeticMultiplicationOrder ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sort:=TypingProgram.sort. Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(map_terms(rn f)). Local Abbreviation one:=Edge.one.
Local Abbreviation env:=(nat->term).
Lemma seed G (e:env)(M:derives G(Propagation.models e)):
 derives G(Stages.seen(Propagation.bank e)Zero(sort(e 5))).
Proof.
 apply(Stages.put G (Propagation.bank e) Zero _ (atom CSort) one).
 - apply and_intro.
   + apply (ObservationProgram.sort_observed _ _ (e 1)(Succ(e 0)));[Propagation.take M|apply ArithmeticAdditionCancellation.extend_right].
   + apply (CostRows.realize CostRows.sort0);[Propagation.take M|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[|apply MeasuredStages.seed_bound].
   apply ArithmeticMultiplicationOrder.right_monotone.
   assert (positive:forall t u,derives G(Le(Succ Zero)(Add(Succ t)u))).
   { intros;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticAdditionCancellation.extend_right]. }
   apply positive.
Qed.
Lemma in_grid G (e:env) n c b F (M:derives G(Propagation.models e))(tab:derives G(Propagation.grid e F))
 (signed:derives G(fact(e 3)(Succ(e 2))Tree[n;c;sort(e 5);sort b]))(limit:derives G(Le c(e 4))):
 derives G(Eq(e 5)b).
Proof.
 pose proof(Propagation.steps _ _ _ M tab)as rules.
 pose proof(Stages.monotonic _ _ _ _ _ tab)as mono.
 assert(edge:derives G(TraceActions.action F(e 4)c(sort(e 5))(sort b))).
 { eapply(EqualityTransport.transfer G (e 2)(e 1)(Succ(e 0))(e 3));[Propagation.take M|exact mono|exact rules|exact signed]. }
 assert(initial:derives G(TraceActions.state F Zero(sort(e 5)))).
 { eapply ObservationGrid.write;[exact tab|apply zero|apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 2 signed)|apply seed,M]. }
 assert(room:derives G(Le(Add Zero c)(e 4)))by(eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|exact limit]).
 pose proof(TraceActions.run _ _ _ _ _ _ Zero false edge room initial)as last.
 pose proof(ObservationGrid.read _ _ _ _ _ _ _ _ tab last)as cell.
 eapply Stages.view;[exact(and_right _ _ _ (and_right _ _ _ cell))|]. intros J f d k mv row paid.
 pose proof(mv _ M)as m;rewrite Propagation.models_ren in m. unfold Stages.row,map_terms in row.
 repeat rewrite Propagation.bank_ren in row.
 eapply(ObservationProgram.sort_inversion J _ (rn f(e 1))(Succ(rn f(e 0))) _ _ Edge.world _ Edge.token d);
 [Propagation.take m|exact(and_left _ _ _ row)].
Qed.
Lemma from_models G (e:env) n c b (M:derives G(Propagation.models e))
 (signed:derives G(fact(e 3)(Succ(e 2))Tree[n;c;sort(e 5);sort b]))(limit:derives G(Le c(e 4))):
 derives G(Eq(e 5)b).
Proof.
 eapply ex_elim;[exact(ObservationGrid.build G Stages.predicate(Propagation.bank e)(e 2)(e 4))|].
 match goal with |-derives (?P::?C) _=>pose proof(and_right _ _ _ (here C P))as q end.
 apply(in_grid _ (act S e) (shift_term n)(shift_term c)(shift_term b)(Var 0)).
 - rewrite <-Propagation.models_ren;apply under,renaming,M.
 - unfold Propagation.grid;unfold represents in q|-*;unfold shape in q|-*.
   eapply(eq_rect _ (derives _) q _);f_equal;apply entry_ext;intro i;unfold map_terms;rewrite Propagation.bank_ren;reflexivity.
 - pose proof(renaming _ _ S signed)as d;rewrite fact_rename in d;apply under;exact d.
 - apply under;exact(renaming _ _ S limit).
Qed.
Theorem separate G W R V H n c a b (raw:derives G(model W R(Succ W)))
 (six:derives G(TypingProgram.model V R(Succ W)H))(signed:derives G(fact H(Succ V)Tree[n;c;sort a;sort b])):
 derives G(Eq a b).
Proof.
 eapply(TerminalAction.with_models G (Edge.observer(Succ W)V c a)(Edge.costs c) R (Succ W)).
 intros J f O K mv obs cost;rewrite Edge.observer_ren in obs;rewrite Edge.costs_ren in cost.
 pose(e:=fun i=>nth i[rn f W;rn f R;rn f V;rn f H;rn f c;rn f a;O;K]Zero).
 eapply(from_models J e (rn f n)(rn f c)(rn f b)).
 - pose proof(mv _ raw)as r;rewrite ArithmeticCheckerFacts.model_rename in r;pose proof(mv _ six)as m;rewrite TypingViews.model_ren in m.
   repeat first [exact r|exact m|exact obs|exact cost|apply and_intro].
 - pose proof(mv _ signed)as s;rewrite fact_rename in s;exact s.
 - apply reflexive.
Qed.
Print Assumptions separate.

Theorem decoded G W R V H n c a b i j (raw:derives G(model W R(Succ W)))
 (six:derives G(TypingProgram.model V R(Succ W)H))(signed:derives G(fact H(Succ V)Tree[n;c;sort a;sort b]))
 (left:derives G(fact R(Succ W)Natural[a;i]))(right:derives G(fact R(Succ W)Natural[b;j])):
 derives G(Eq i j).
Proof.
 eapply(ArithmeticNaturalFunctionality.natural_unique G W R b _ _ raw);[|exact right].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [a;i]);[|exact left].
 exact(separate _ _ _ _ _ _ _ _ _ raw six signed,(eq_reflexivity _ _,tt)).
Qed.
Definition sentence:=Nat.iter 8 All (Imp(model(Var 7)(Var 6)(Succ(Var 7)))
 (Imp(TypingProgram.model(Var 5)(Var 6)(Succ(Var 7))(Var 4))
 (Imp(fact(Var 4)(Succ(Var 5))Tree[Var 3;Var 2;sort(Var 1);sort(Var 0)])(Eq(Var 1)(Var 0))))).
Theorem universal:derives [] sentence.
Proof. do 8 apply all_intro;do 3 apply imp_intro;eapply separate;[do 2 apply under|apply under|];apply here. Qed.
Print Assumptions decoded.
Print Assumptions universal.
