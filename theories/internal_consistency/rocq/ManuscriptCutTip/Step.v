(** Replay a recorded original shift at the actual adjacent digit. *)
From Stdlib Require Import List.
From ManuscriptCutTip Require Scoped TipState.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFiniteComprehension
 ArithmeticShiftEnvelopes ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition tables(e:env) R:=And(model(e 5)(e 6)(Succ(e 5)))(And(model(Scoped.width(e 1))R(Succ(Scoped.width(e 1))))
 (And(Le(ArithmeticShiftEnvelopes.limit(Scoped.width(e 1)))(e 5))(Le(CutSpine.word e)(e 5)))).
Lemma tables_ren e R f:rename_formula f(tables e R)=tables(mapped(rn f)e)(rn f R).
Proof. unfold tables;cbn [rename_formula];rewrite !model_rename;cbn[rename_term];
 rewrite ArithmeticShiftEnvelopes.limit_rename,Scoped.width_ren;reflexivity. Qed.
Definition next(v:env):env:=fun i=>nth i[v 7;binary GExtend(v 1)(v 10);v 8;binary GExtend(v 3)(v 11);v 9;Succ(v 6)]Zero.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Lemma decoded G e R T i x y v (bank:derives G(tables e R))(h:derives G(Le(Succ i)(e 1)))
 (old:derives G(TipState.state e R T i))(bound:derives G(Le y(CutSpine.word e)))
 (dx:derives G(digit T(Succ(CutSpine.word e))i x))(dy:derives G(digit T(Succ(CutSpine.word e))(Succ i)y))
 (link:derives G(CutSpine.link true e v i x y)):derives G(TipState.state e R T(Succ i)).
Proof.
 pose(data:=and_right _ _ _ link);cbn[ArithmeticClauseInvariant.formulas]in data.
 pose(src:=and_left _ _ _ bank);pose(b:=and_right _ _ _ bank);pose(cost:=and_right _ _ _ b).
 pose(xeq:=and_left _ _ _ data);pose(yeq:=and_left _ _ _(and_right _ _ _ data)).
 pose(prev:=TipState.read G e v R T i(v 6)src old(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ xeq dx) ltac:(pull data)).
 pose(advance:=Scoped.binder G(e 1)R(e 5)(e 6)i(v 6)(v 4)(v 9)(and_left _ _ _ b)src(and_left _ _ _ cost)h prev ltac:(pull data)).
 eapply(TipState.put G e(next v)R T(Succ i));[|exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ yeq dy)|pull data|exact advance].
 exact(transitive _ _ _ _ (left_equality _ _ _ _ yeq bound)(and_right _ _ _ cost)).
Qed.
Definition digits(e:env) T i x y:=And(Le y(CutSpine.word e))(And(digit T(Succ(CutSpine.word e))i x)(digit T(Succ(CutSpine.word e))(Succ i)y)).
Lemma digits_ren e T i x y f:rename_formula f(digits e T i x y)=digits(mapped(rn f)e)(rn f T)(rn f i)(rn f x)(rn f y).
Proof. unfold digits;cbn[rename_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Lemma edge G e R T i x y (bank:derives G(tables e R))(h:derives G(Le(Succ i)(e 1)))
 (old:derives G(TipState.state e R T i))(ends:derives G(digits e T i x y))
 (link:derives G(CutSpine.edge true e i x y)):derives G(TipState.state e R T(Succ i)).
Proof.
 eapply(RoundLogic.eliminate G 12 _ (CutSpine.template true)[i;x;y]e _ link).
 intros J f m v fits data;cbn[map] in data;rewrite CutSpine.link_at in data;rewrite TipState.state_ren.
 pose proof(m _ bank)as b;rewrite tables_ren in b.
 pose proof(m _ old)as prev;rewrite TipState.state_ren in prev.
 pose proof(m _ ends)as d;rewrite digits_ren in d.
 exact(decoded _ _ _ _ _ _ _ _ b(m _ h)prev(and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))(and_right _ _ _(and_right _ _ _ d))data).
Qed.
Theorem line G e R T i (bank:derives G(tables e R))(h:derives G(Le(Succ i)(e 1)))
 (old:derives G(TipState.state e R T i))(line:derives G(RoundPath.line(CutSpine.edge_code true)T(CutSpine.word e)i e)):
 derives G(TipState.state e R T(Succ i)).
Proof.
 eapply(RoundPath.read_line _ _ _ _ _ _ _ line);intros J f m x y xb yb d;rewrite TipState.state_ren.
 pose proof(m _ bank)as b;rewrite tables_ren in b.
 pose proof(m _ old)as prev;rewrite TipState.state_ren in prev.
 pose proof(and_right _ _ _(and_right _ _ _ d))as action;rewrite CutSpine.edge_at in action.
 exact(edge _ _ _ _ _ _ _ b(m _ h)prev(and_intro _ _ _ yb(and_intro _ _ _ (and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))))action).
Qed.
Print Assumptions line.
