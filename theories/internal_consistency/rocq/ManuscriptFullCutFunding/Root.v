(** The measured product opening is supplied by the operator child. The
    physical application supplies its operand and pays the observation. *)
From Stdlib Require Import List.
From ManuscriptFullCutFunding Require Price Hardware Stage Publication Coordinates.
From ManuscriptFormationGraph Require Application ProductRows RuleGraph CutWalk.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From SourceInduction Require SourceLengths.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticTypedSourceTreeViews
 ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation digit t i v:=(ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)i)v).
Local Abbreviation key:=ManuscriptFullCutFunding.Price.key.
Local Abbreviation data W R V H a w p:=(ProductRows.data(ManuscriptFormationGraph.Application.env_for W R V H(a 0)(a 1)(a 4)(a 5)p)w).

Definition use G t W R a w p q h z Z:=forall J f,mv G J f->forall S H O K L P F u lu b lb,
 let e:=Stage.window(rn f W)(rn f R)(act f a)(act f w)(rn f p)(rn f q)S H O K L P F in
 derives J(Hardware.room(act f t)(rn f W)(key(act f a)(rn f p)(rn f q))(rn f z))->
 Stage.site J e(rn f(w 7))(rn f h)(rn f(a 8))(rn f(w 1))(rn f(w 5))->
 derives J(Publication.operand e u lu)->derives J(Publication.family e(rn f p)(rn f(w 7))(rn f h)b lb)->
 derives J(rename_formula f Z).

Lemma depth_room G W V a p q (stage:le G V(Workspace.price W)):le G V(Board.V W(key a p q)).
Proof. eapply transitive;[exact stage|];apply ArithmeticTermTowerBounds.monotone.
 eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G W)|].
 eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))|apply ArithmeticAdditionCancellation.extend_right].
Qed.

Theorem from_digits G t a w p q h lo hi W R V0 H0 z Z
 (entry:derives G(TraceEntry.entry t))(app:derives G(row(t 20)(t 21)Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(key a p q)))
 (gap:le G(Succ(Succ(Succ lo)))hi)(size:le G hi(t 10))(lower:derives G(digit t lo W))(upper:derives G(digit t hi z))
 (raw:derives G(model W R(Succ W)))(earlier:derives G(Depth.model V0 H0))(grow:le G V0(Board.V W(key a p q)))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.application a))
 (operand:derives G(row(t 20)(t 21)Tree[q;tj(a 0)(a 1)(a 7)(a 4)]))
 (forms:derives G(data W R V0 H0 a w p))(depth:derives G(Depth.tree V0 H0(w 7)h))(below:le G h p)
 (go:use G t W R a w p q h z Z):derives G Z.
Proof.
 pose(facts:=Hardware.at_application _ _ _ _ _ _ _ _ _ entry app occ gap size lower upper).
 pose(src:=and_left _ _ _(and_left _ _ _ entry)).
 pose(old:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (and_left _ _ _ facts)src raw operand).
 pose(gd:=Carriers.guards _ _ _ _ _ _ _ src raw(and_left _ _ _ facts)guard).
 eapply(Hardware.from_digits G t a p q lo hi W z Z entry app occ gap size lower upper).
 intros J f m S H O K L P F;cbv zeta;intros bank bounds.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ earlier)as ht;rewrite Depth.model_ren in ht.
 pose proof(m _ grow)as inc;cbn[rename_formula]in inc;rewrite Board.v_ren in inc.
 unfold ManuscriptFullCutFunding.Price.key in inc;rewrite ManuscriptFormationOperator.Application.code_ren in inc.
 pose proof(m _ gd)as guards;unfold RuleGraph.guard in guards;rewrite CutWalk.values_ren in guards.
 pose proof(m _ old)as arg;rewrite fact_rename in arg;cbn [map]in arg;rewrite ArithmeticTypedSourceTreeViews.tj_rename in arg.
 pose proof(m _ forms)as source;rewrite ManuscriptFormationGraph.Application.data_ren in source.
 pose proof(m _ depth)as measured;unfold Depth.tree in measured;rewrite DepthView.row_ren in measured.
 pose(s:=Stage.at_family J(rn f W)(rn f R)(rn f V0)(rn f H0)(act f a)(act f w)(rn f p)(rn f q)(rn f h)
  S H O K L P F dst ht inc bank guards arg source measured(m _ below)).
 eapply(Publication.from_site _ _ _ _ _ _ _ _ _ s(m _ below)).
 intros I l ml u lu b lb seen arg_rows fam_rows.
 set(v:=fun i=>l(f i)). assert(comp:mv G I v)by(intros A proof;unfold v;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(ml _ (m _ proof))).
 set(e:=Stage.window(rn v W)(rn v R)(act v a)(act v w)(rn v p)(rn v q)(rn l S)(rn l H)(rn l O)(rn l K)(rn l L)(rn l P)(rn l F)).
 assert(eqv:forall i,act l(Stage.window(rn f W)(rn f R)(act f a)(act f w)(rn f p)(rn f q)S H O K L P F)i=e i).
 { intro i;rewrite Coordinates.window;unfold e,Stage.window,ManuscriptFullCutFunding.Price.key;rewrite <- !ManuscriptFormationOperator.Application.code_ren;unfold act,v;
   rewrite !ArithmeticEquality.rename_term_comp;reflexivity. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I v comp(rn l S)(rn l H)(rn l O)(rn l K)(rn l L)(rn l P)(rn l F)u lu b lb).
 - pose proof(comp _ facts)as funds;rewrite Hardware.room_ren in funds;unfold ManuscriptFullCutFunding.Price.key in funds;
   rewrite ManuscriptFormationOperator.Application.code_ren in funds;exact funds.
 - pose(published:=Coordinates.site _ _ _ _ _ _ _ _ eqv seen);unfold act in published;rewrite !ArithmeticEquality.rename_term_comp in published;exact published.
 - rewrite (Coordinates.operand _ _ _ _ eqv) in arg_rows;exact arg_rows.
 - rewrite (Coordinates.family _ _ _ _ _ _ _ eqv) in fam_rows;unfold act in fam_rows;rewrite !ArithmeticEquality.rename_term_comp in fam_rows;exact fam_rows.
Qed.
Print Assumptions from_digits.
