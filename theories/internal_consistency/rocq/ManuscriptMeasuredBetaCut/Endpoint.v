(** Publish the contractum at the original beta rule's stated classifier and
    height allowance. Only the family, body and operand slots are read here. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBetaCut Require Physical.
From ManuscriptFormationOperator Require Side Reserve Tiles Staged.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationGraph Require CutCodomain RuleGraph CutWalk.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedEnvironmentBounds ArithmeticFiniteSetActions ArithmeticScopeCarrier
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R:=(fact R(Succ W)).
Lemma funded G W c lo out (sw:le G W lo)(cw:le G c lo)(fee:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out):
 le G(ArithmeticScopeCarrier.scope_limit(StagePrice.cost W c))out.
Proof.
 pose(fit:=fun i=>match i as j return le G(StagePrice.inputs W c j)lo with 0=>sw|S _=>cw end).
 pose(bill:=ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.scope_limit(StagePrice.cost(Var 0)(Var 1)))G(StagePrice.inputs W c)lo fit).
 exact(transitive _ _ _ _ bill(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ 2442 Reserve.enough G lo)fee)).
Qed.
Theorem right G W R (a:env) p0 p1 p2 q c lo out
 (raw:derives G(model W R(Succ W)))
 (physical:derives G(Eq(RuleGraph.digit RuleGraph.beta a[p0;p1;p2;q])c))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (family:derives G(row W R Tree[p1;Physical.family a]))
 (body:derives G(row W R Tree[p2;Physical.body a]))
 (operand:derives G(row W R Tree[q;Physical.operand a]))
 (source_room:le G W lo)(parent_room:le G c lo)(fee:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out):
 derives G(Side.saved out(Physical.result a)c).
Proof.
 pose(pay:=Physical.height G a p0 p1 p2 q c physical).
 pose(cost:=funded _ _ _ _ _ source_room parent_room fee).
 eapply(Tiles.open_tables G(Board.Q W c)(Board.V W c)(Board.U W) _).
 intros J f m P H K raw_size depth_size tables.
 unfold Board.U in tables;rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tables.
 rewrite Board.q_ren in raw_size;rewrite Board.v_ren in depth_size.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 Ltac normalize_slot name def:=
   unfold def in name;rewrite fact_rename in name;
   cbn[map]in name;rewrite ArithmeticTypedSourceTreeViews.tj_rename in name;
   repeat first[rewrite ArithmeticBinaryConstructors.binary_rename in name|rewrite ArithmeticArgumentPruning.unary_rename in name].
 pose proof(m _ family)as fm0;normalize_slot fm0 Physical.family.
 pose proof(m _ body)as t;normalize_slot t Physical.body.
 pose proof(m _ operand)as u;normalize_slot u Physical.operand.
 pose(ac:=act f a).
 pose(intake:=Physical.entry J(rn f W)(rn f R)(rn f c)(rn f q)ac P H K gd).
 pose(result:=Physical.at_tables J(rn f W)(rn f R)(rn f c)ac(rn f p1)(rn f p2)(rn f q)P H K src tables
   (and_left _ _ _ intake)(and_right _ _ _ intake)fm0 t u(m _ pay)).
 pose(width:=Board.V(rn f W)(rn f c)). pose(raw_width:=Board.Q(rn f W)(rn f c)).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J raw_width).
 pose(floor:=Staged.store_floor J width).
 pose(bank:=fun i=>nth i[raw_width;P;width;H]Zero).
 rewrite Side.moved. unfold Physical.result at 1;rewrite ArithmeticTypedSourceTreeViews.tj_rename.
 apply(Side.put J _ _ _ (StagePrice.cost(rn f W)(rn f c))bank).
 - pose proof(m _ cost)as bound;cbn[rename_formula]in bound.
   rewrite ArithmeticScopeCarrier.scope_limit_rename in bound.
   unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity in bound;cbn[rename_term]in bound;rewrite Board.v_ren in bound;exact bound.
 - intros [|[|[|[|i]]]] hi;try lia;unfold bank;cbn[nth].
   + exact(transitive _ _ _ _ qv floor).
   + exact(transitive _ _ _ _ raw_size(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv)).
   + exact floor.
   + exact depth_size.
 - unfold Side.data;apply and_intro;[exact(and_left _ _ _ tables)|].
   exact(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ tables))result).
Qed.
Print Assumptions funded.
Print Assumptions right.
