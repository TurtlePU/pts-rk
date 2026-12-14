(** The replacement recorded at a cut tip is the indicated offset of the
    original operand, including when its free variables cross every binder. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Digit Tape Offsets.
From ManuscriptCutOffset Require Bank Actions Allocate Hidden Price.
From ManuscriptCutContext Require Path.
From ManuscriptCutTip Require TipState Step.
From ManuscriptFormationGraph Require CutSpine CutFrames CutAppBase CutBranches.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation ready:=ArithmeticOffsetSubstitutionSetup.conditions.
Definition params W n t (v:env):env:=fields[W;n;t]v.
Definition aux (p:env) j:=p(3+j).
Definition config (e p:env):env:=fun i=>nth i[Zero;p 0;Zero;Zero;Zero;e 5;e 6]Zero.
Definition P e p:=Actions.small(config e p)(aux p).
Lemma P_ren e p f:ArithmeticOffsetSubstitutionSetup.rename_parameters f(P e p)=P(mapped(rn f)e)(mapped(rn f)p).
Proof. exact(Hidden.bank_ren(config e p)(aux p) f). Qed.
Definition funds e p:=And(ready(P e p))(And(Le(e 1)(Bank.source(p 0)))(row(Bank.source(p 0))(aux p 0)Scope[p 1;p 2])).
Lemma funds_ren e p f:rename_formula f(funds e p)=funds(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold funds;cbn [rename_formula];rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,P_ren,fact_rename,Allocate.source_ren;reflexivity. Qed.
Definition given:=Tape.Assumptions funds funds_ren.
Definition image p i u:=ArithmeticOffsetShiftProgram.fact(aux p 2)(Succ(Bank.images(p 0)))Zero i(p 2)u.
Definition test:=image(tailvars 6)(Var 5)(Var 4).
Lemma literal p v i:Digit.holds test p v i=image p i(v 4).
Proof. unfold Digit.holds,test,RoundLogic.call at 1;unfold image;rewrite ArithmeticOffsetShiftProgram.fact_subst.
 cbn [subst_term];unfold Bank.images,Bank.source;rewrite ArithmeticOffsetShiftEnvelopes.limit_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma respects:Digit.respects test.
Proof. intros G p v w i same old;rewrite literal in old|-*;eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|
 apply eq_reflexivity|exact(TipState.coordinate G v w 4 ltac:(lia)same)|exact old]. Qed.
Lemma advance:Tape.advance true given test.
Proof.
 intros G e p i v x y bank cap link before;rewrite literal in before|-*.
 pose(b:=and_left _ _ _ bank);pose(rest:=and_right _ _ _ bank).
 pose(parts:=and_right _ _ _ link);cbn[ArithmeticClauseInvariant.formulas]in parts.
 eapply(Offsets.next G(P e p)(p 1)(p 2)i(v 4)(v 9)b(transitive _ _ _ _ cap(and_left _ _ _ rest))(and_right _ _ _ rest) before).
 do 7 apply and_right in parts;exact(and_left _ _ _ parts).
Qed.
Theorem from_bank G e v w T seed n (raw:derives G(model(e 1)(e 2)(Succ(e 1))))(bank:derives G(ready(Actions.small e v)))
 (table:derives G(Actions.physical e))(room:derives G(Le(Bank.images(e 1))(e 19)))
 (geo:derives G(CutFrames.geometry e))(scope:derives G(row(e 1)(e 2) Scope[n;e 16]))(cap:derives G(Le(w 5)(e 1)))
 (trace:derives G(CutFrames.traces true e w T seed)):
 derives G(CutSpine.act_term false e Zero(w 5)(e 16)(w 4)).
Proof.
 pose(p:=params(e 1)n(e 16)v).
 pose(sc:=ArithmeticScopeCarrier.lift_fact G(e 1)(Bank.source(e 1))(e 2)(v 0) Scope _
  (reflexive _ _)raw(ArithmeticOffsetSubstitutionSetup.source_model _ _ bank)scope).
 pose(b:=and_intro _ _ _ bank(and_intro _ _ _ (ArithmeticScopeCarrier.carrier_bound G(e 1)(Bank.source(e 1))(reflexive _ _))sc)).
 eapply(Actions.write G e v Zero(w 5)(e 16)(w 4)bank table room).
 change(derives G(image p(w 5)(w 4)));rewrite <-literal.
 eapply(Tape.walk G true given test e p T(w 5)(CutAppBase.base e)w);[apply ArithmeticOffsetShiftProgram.fact_bounded|exact respects|exact advance|exact b| |exact cap|exact(and_right _ _ _ trace)|].
 - eapply Path.root_price;[exact(and_left _ _ _ geo)|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))) ].
 - rewrite literal;exact(Offsets.start G(Actions.small e v)n(e 16)bank sc).
Qed.
Print Assumptions from_bank.
