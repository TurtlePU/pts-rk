(** Identify an independently supplied zero-rank replacement and serialize
    its actual shifted output for the next substitution clause. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceCoherence Require Import UntaggedFunction UntaggedView UntaggedRows ShiftView ShiftCode ShiftPacket UntaggedShift.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticModelCarrier ArithmeticSerializationBounds ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem shifted G W R H U P X K k x y v Z
 (raw:derives G(model W R(Succ W)))(T:derives G(Untagged.table(width W)H))(M:derives G(model U P(Succ U)))
 (fits:derives G(Le(Workspace.price(width W))U))(N:derives G(model X K(Succ X)))(inc:derives G(Le U X))
 (price:derives G(Le(ArithmeticSerializationBounds.limit U)X))(input:derives G(graph W R k x y))
 (old:derives G(Untagged.row(width W)H x v))
 (use:forall J f v',mv G J f->derives J(ready(rn f W)(rn f H)(rn f y)v')->
 derives J(graph(rn f X)(rn f K)(rn f k)(rn f v)v')->derives J(fact(rn f K)(Succ(rn f X))Code[v'])->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(z:=fun i=>nth i[W;R;H;U;P]Zero).
 eapply(ShiftPacket.take _ z _ _ _ _ (from_shift _ _ _ _ _ _ _ _ _ raw T M fits input));intros J f a b m ta tb s.
 pose proof(m _ old)as h;rewrite row_ren in h.
 pose proof(m _ T)as t;rewrite table_ren in t.
 assert(w:rn f(width W)=width(rn f W))by(rewrite <-(ArithmeticSubstitutionComposition.term_variables (width W) f),width_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity).
 rewrite w in h,t.
 pose(eq:=unique _ _ _ _ _ _ _ _ t t (and_left _ _ _ ta)h).
 pose proof(m _ M)as m0;rewrite model_rename in m0.
 pose proof(m _ N)as m1;rewrite model_rename in m1.
 pose proof(m _ price)as fee;cbn [rename_formula] in fee;rewrite ArithmeticSerializationBounds.limit_rename in fee.
 apply(use _ f b m tb).
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact eq|apply eq_reflexivity|].
   exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ inc)m0 m1 s).
 - exact(ShiftCode.code _ _ _ _ _ _ _ _ m0 m1 fee s).
Qed.
Print Assumptions shifted.
