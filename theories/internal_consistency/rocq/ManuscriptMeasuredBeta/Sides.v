(** Open one raw checker and one height table for both sides of beta. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticIteratedEnvironmentBounds
 ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptMeasuredBeta Require Rows Redex.
From ManuscriptMeasuredBetaCut Require Physical.
From ManuscriptFormationOperator Require Side Reserve Tiles Staged.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationGraph Require CutClause CutWalk GraftBudget RuleGraph MeasuredRow.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation Q := Board.Q.
Local Abbreviation V := Board.V.

Theorem measured G W R S H K (a:env) p f t u (c:=Rows.root a p f t u)
 (src:derives G(model W R(Succ W)))(tables:derives G(Three.models(Q W c)(V W c)(Board.U W)S H K))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))(four:derives G(Rows.ports W R a p f t u)):
 derives G(And(MeasuredRow.pack(Q W c)S(V W c)H(Rows.left a)c)
              (MeasuredRow.pack(Q W c)S(V W c)H(Rows.right a)c)).
Proof.
 pose(funds:=Tiles.ready G W R c S H K tables).
 pose(l:=Redex.measured G W R S H K a p f t u src(and_left _ _ _ funds)guard four).
 pose(data:=Physical.entry G W R c u a S H K guard).
 pose(rest:=and_right _ _ _ four).
 pose(r:=Physical.at_tables G W R c a f t u S H K src tables(and_left _ _ _ data)(and_right _ _ _ data)
   (and_left _ _ _ rest)(and_left _ _ _(and_right _ _ _ rest))(and_right _ _ _(and_right _ _ _ rest))
   (Physical.height G a p f t u c(eq_reflexivity _ _))).
 exact(and_intro _ _ _ l r).
Qed.

Lemma root_ren a p f t u v : rn v(Rows.root a p f t u)=Rows.root(act v a)(rn v p)(rn v f)(rn v t)(rn v u).
Proof. unfold Rows.root,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node.
 rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.

Theorem saved G W R (a:env) p f t u lo out (c:=Rows.root a p f t u)
 (src:derives G(model W R(Succ W)))(guard:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (four:derives G(Rows.ports W R a p f t u))(small:le G W lo)(cap:le G c lo)
 (fee:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out):
 derives G(And(Side.saved out(Rows.left a)c)(Side.saved out(Rows.right a)c)).
Proof.
 pose(fit:=fun i=>match i as j return le G(StagePrice.inputs W c j)lo with 0=>small|S _=>cap end).
 pose(bill:=ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.scope_limit(StagePrice.cost(Var 0)(Var 1)))G(StagePrice.inputs W c)lo fit).
 pose(cost:=transitive _ _ _ _ bill(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ 2442 Reserve.enough G lo)fee)).
 eapply(Tiles.open_tables G(Q W c)(V W c)(Board.U W));intros J v m S H K rs hs tables.
 unfold Board.U in tables;rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tables.
 rewrite Board.q_ren in rs;rewrite Board.v_ren in hs.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ four)as kids;rewrite Rows.ports_ren in kids.
 pose proof(m _ src)as old;rewrite model_rename in old.
 unfold c in tables,rs,hs;rewrite root_ren in tables,rs,hs.
 pose(c':=Rows.root(act v a)(rn v p)(rn v f)(rn v t)(rn v u)).
 pose(both:=measured J(rn v W)(rn v R)S H K(act v a)(rn v p)(rn v f)(rn v t)(rn v u)old tables gd kids).
 pose(q:=Q(rn v W)c'). pose(h:=V(rn v W)c').
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J q).
 pose(floor:=Staged.store_floor J h).
 pose(bank:=fun i=>nth i[q;S;h;H]Zero).
 assert(pay:le J(ArithmeticScopeCarrier.scope_limit(StagePrice.cost(rn v W)c'))(rn v out)).
 { pose proof(m _ cost)as price;change (le J(rn v(ArithmeticScopeCarrier.scope_limit(StagePrice.cost W c)))(rn v out)) in price;rewrite ArithmeticScopeCarrier.scope_limit_rename in price.
   unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity,c in price;cbn [rename_term]in price;rewrite Board.v_ren,root_ren in price;exact price. }
 assert(bounds:forall i,i<4->le J(bank i)(StagePrice.cost(rn v W)c')).
 { intros [|[|[|[|i]]]] idx;try lia;cbn [bank nth].
   - exact(transitive _ _ _ _ qv floor).
   - exact(transitive _ _ _ _ rs(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv)).
   - exact floor.
   - exact hs. }
 assert(put:forall j,derives J(MeasuredRow.pack q S h H j c')->derives J(Side.saved (rn v out) j c')).
 { intros j tr;apply(Side.put _ _ _ _ (StagePrice.cost(rn v W)c')bank pay bounds).
   exact(and_intro _ _ _ (and_left _ _ _ tables)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ tables))tr)). }
 cbn [rename_formula];rewrite !Side.moved;unfold c;rewrite root_ren.
 change (Rows.left a) with (tj(a 0)(a 1)(binary TApp(binary TLam(a 4)(a 6))(a 7))(a 12)).
 unfold Rows.right;rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename.
 exact(and_intro _ _ _ (put _ (and_left _ _ _ both))(put _ (and_right _ _ _ both))).
Qed.
Print Assumptions measured.
Print Assumptions saved.
