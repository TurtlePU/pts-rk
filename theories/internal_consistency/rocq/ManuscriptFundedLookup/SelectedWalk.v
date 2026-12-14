(** Lift the selected-index classifier on each actual source extension. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Digit Tape Classifier.
From ManuscriptCutTip Require Step.
From ManuscriptCutContext Require Path.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence
 ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftTotality ArithmeticOffsetShiftZero ArithmeticOffsetShiftProgram
 ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation row B R:= (fact R(Succ B)).
Local Abbreviation raw B R:= (model B R(Succ B)).
Local Abbreviation ready:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation M:=Classifier.machine.
Definition funds e (p:env):=And(ready(M p))(And(raw(p 8)(p 9))(And(Le(ArithmeticOffsetShiftEnvelopes.limit(p 8))(p 0))
 (And(row(p 8)(p 9)Scope[p 10;p 6])(And(raw(p 4)(p 5))(And(Le(Workspace.price(p 2))(p 4))(Le(e 1)(p 8))))))).
Lemma funds_ren e p f:rename_formula f(funds e p)=funds(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold funds;cbn [rename_formula];rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename,!model_rename,fact_rename,
 ArithmeticOffsetShiftEnvelopes.limit_rename;unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition given:=Tape.Assumptions funds funds_ren.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition choose G e p i Z (bank:derives G(funds e p))(paid:derives G(Le i(p 8)))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall y,
   derives J(Classifier.off(mapped(rn f)p)(rn f i)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(c:=and_left _ _ _ bank).
 eapply ex_elim;[exact(ArithmeticOffsetShiftTotality.shift_total G(p 8)(p 9)(p 0)(p 7)(p 1)i(p 10)Zero(p 6)
   ltac:(part bank)(ArithmeticOffsetShiftCoherenceSetup.original_model G(M p)c)(ArithmeticOffsetShiftCoherenceSetup.offset_model G(M p)c)
   ltac:(part bank)paid(zero _ _)ltac:(part bank))|].
 match goal with |-derives (?B::?K) _=>exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G B)(Var 0)(and_right _ _ _(and_right _ _ _(here K B))))end.
Qed.
Lemma advance:Tape.advance true given Classifier.test.
Proof.
 intros G e p i v x y bank cap link before;rewrite Classifier.literal in before|-*.
 eapply Classifier.read;[exact before|];intros J f mv a old;rewrite Classifier.has_ren.
 pose proof(mv _ bank)as b;change(derives J(rename_formula f(funds e p)))in b;rewrite funds_ren in b.
 pose(cost:=transitive _ _ _ _ (mv _ cap) ltac:(part b):derives J(Le(Succ(rn f i))((mapped(rn f)p)8))).
 eapply(choose J(mapped(rn f)e)(mapped(rn f)p)(Succ(rn f i))_ b cost).
 intros K g mg a' next;rewrite Classifier.has_ren.
 pose proof(mg _ b)as B;rewrite funds_ren in B.
 pose proof(mg _ (and_left _ _ _ old))as previous;unfold Classifier.off in previous;rewrite ArithmeticOffsetShiftProgram.fact_rename in previous.
 pose proof(mg _ (and_right _ _ _ old))as prior;unfold Classifier.inv in prior;rewrite SelectedLookup.invariant_ren in prior.
 pose(p':=mapped(rn g)(mapped(rn f)p));pose(co:=and_left _ _ _ B).
 pose(sh:=ArithmeticOffsetShiftCoherence.adjacent K(M p')Zero(rn g(rn f i))(p' 6)(rn g a)a' co previous next).
 apply(Classifier.put _ _ _ _ a');apply and_intro;[exact next|].
 change(derives K(Classifier.inv p'(Succ(rn g(rn f i)))(rn g(rn f(binary GExtend(v 1)(v 10))))a')).
 rewrite !ArithmeticBinaryConstructors.binary_rename.
 exact(SelectedLookup.extend K(p' 2)(p' 3)(p' 4)(p' 5)_ _ _ _ _
   (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ co)ltac:(part B)ltac:(part B)sh prior).
Qed.
Theorem run G e p w T seed (bank:derives G(funds e p))(geo:derives G(CutFrames.geometry e))
 (same:derives G(Eq(e 14)(p 6)))(cap:derives G(Le(w 5)(e 1)))(trace:derives G(CutFrames.traces true e w T seed)):
 derives G(Classifier.has p(w 5)(w 1)).
Proof.
 rewrite <-(Classifier.literal p w(w 5)).
 eapply(Tape.walk G true given Classifier.test e p T(w 5)(CutAppBase.base e)w Classifier.small Classifier.respects advance bank).
 - eapply Path.root_price;[exact(and_left _ _ _ geo)|part geo].
 - exact cap.
 - exact(and_right _ _ _ trace).
 - rewrite Classifier.literal;eapply(choose G e p Zero _ bank(zero _ _));intros J f mv y edge;rewrite Classifier.has_ren.
   pose proof(mv _ bank)as b;rewrite funds_ren in b;pose(q:=mapped(rn f)p);pose(c:=and_left _ _ _ b).
   pose(id:=ArithmeticOffsetShiftZero.zero_identity J(M q)Zero(q 6)y c edge).
   pose(same':=ArithmeticEquality.transitivity _ _ _ _ (mv _ same)(ArithmeticEquality.symmetry _ _ _ id)).
   apply(Classifier.put _ _ _ _ y);apply and_intro;[exact edge|].
   change(derives J(Classifier.inv q Zero(rn f(binary GExtend(e 13)(e 14)))y)).
   rewrite ArithmeticBinaryConstructors.binary_rename.
   pose(init:=SelectedLookup.initial J(q 2)(q 3)(q 4)(q 5)(rn f(e 13))y
    (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ c)ltac:(part b)
    (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)ltac:(part b))).
   eapply Classifier.inv_context;[|exact init].
   apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ same')].
Qed.
Print Assumptions run.
