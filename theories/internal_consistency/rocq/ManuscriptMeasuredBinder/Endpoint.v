(** Original rule 12, with independent domains and universe families. *)
From Stdlib Require Import List Lia.
From SourceInduction Require Assembler PacketSchedule.
From ManuscriptMeasuredRules Require Ports Physical.
From ManuscriptMeasuredBinder Require Bank Select Node Projection SortSide SortProduct.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation source:=RuleGraph.product_eq.
Local Abbreviation target:=RuleGraph.product.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma side G W R lo out right a p q i
 (b:=Projection.product right a)(c:=RuleGraph.digit source a[p;q])
 (M:derives G(model W R(Succ W)))(tree:derives G(row W R Tree[c;RuleGraph.label source a]))
 (guard:derives G(RuleGraph.guard W R source a))(ticket:derives G(Ports.ticket W R lo out source a[p;q]))
 (shape:derives G(Eq(U i)(b 5)))(grade:derives G(Eq(nc 0)(a 9))):
 derives G(Side.saved out(RuleGraph.label target b)c).
Proof.
 pose(pair:=Ports.sides G W R lo out source a[p;q]0(a 0)(a 1)(a 4)(a 5)(U(a 8))
   eq_refl ltac:(cbn;lia)eq_refl ticket).
 assert(dom:derives G(Side.saved lo(SortProduct.dom b)p)).
 { destruct right;[exact(and_right _ _ _ pair)|exact(and_left _ _ _ pair)]. }
 pose(fee:=and_left _ _ _ (and_right _ _ _ ticket)).
 pose(wlo:=and_left _ _ _ ticket).
 pose(cap:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tree)wlo).
 pose(gd:=Projection.guards G W R right a guard).
 pose(fits:=Projection.fit G W R right a guard).
 pose(margin:=Projection.margin G p q).
 pose(last:=Projection.last G(RuleGraph.label source a)(RuleGraph.key source a)[p;q]).
 eapply(Projection.sort_number G W R _ i(b 5)_ M(Projection.body_scope _ _ _ _ gd)shape).
 intros J f move iv idx;rewrite Side.moved,CutClause.label_ren.
 pose proof(move _ M)as raw;rewrite model_rename in raw.
 pose proof(move _ gd)as g0;unfold RuleGraph.guard in g0;rewrite ManuscriptFormationGraph.CutWalk.values_ren in g0.
 pose proof(move _ dom)as sd;rewrite Side.moved,SortProduct.dom_ren in sd.
 pose proof(move _ shape)as sh;cbn [rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh.
 pose proof(move _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 refine(SortSide.save J(rn f W)(rn f R)(rn f lo)(rn f out)(act f b)(rn f p)(rn f i)iv(rn f(codes[p;q]))(rn f c) _ paid).
 constructor;first[exact raw|exact(move _ wlo)|exact(fun j=>move _ (transitive _ _ _ _ (fits j)wlo))|
 exact g0|exact idx|exact sh|exact(move _ grade)|exact sd|exact(move _ margin)|exact(move _ last)|exact(move _ cap)].
Qed.
Theorem product G W R lo out a ps i j
 (size:length ps=length(RuleGraph.kids source a))
 (M:derives G(model W R(Succ W)))
 (tree:derives G(row W R Tree[RuleGraph.digit source a ps;RuleGraph.label source a]))
 (guard:derives G(RuleGraph.guard W R source a))(ticket:derives G(Ports.ticket W R lo out source a ps))
 (left:derives G(Eq(U i)(a 6)))(right:derives G(Eq(U j)(a 7)))(grade:derives G(Eq(nc 0)(a 9))):
 derives G(PacketSchedule.packet Joint.joint out(RuleGraph.digit source a ps)(RuleGraph.label source a)).
Proof.
 destruct ps as [|p [|q [|s ps]]];try discriminate.
 exact(Joint.equality _ _ _ _ _ _ _ _
   (side G W R lo out false a p q i M tree guard ticket left grade)
   (side G W R lo out true a p q j M tree guard ticket right grade)).
Qed.
Print Assumptions product.
