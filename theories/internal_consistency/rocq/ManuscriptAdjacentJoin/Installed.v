(** Compare the independent occurrences using the funded boards and the actual
    measured witnesses opened on those boards. *)
From ManuscriptAdjacentTransport Require Context.
From ManuscriptAdjacentJoin Require Finish.
From ManuscriptTransportBoard Require Prepared.
From ManuscriptMeasuredRebase Require Public Insertion Converted.
From ManuscriptFormationGraph Require CutState.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptShiftSchema Require Schema.
From ManuscriptObservationCost Require Import BoundedWalk.
From Stdlib Require Import List.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation le G n m := (derives G(Le n m)).

Theorem compare {G B R V H a d c h x t y u cap trace tags lhs rhs s r v}
 (P:Prepared.supply G B R V H a d c h x t y u cap cap s r v)
 (C:Context.comparison G trace tags B cap a x lhs rhs)
 cu hu p hp full labels raised marks
 (e:=Prepared.lift B R a cap s)
 (lookup:derives G(fact(s 0)(Succ(Public.Q B cap))Tree[cu;Converted.operand a]))
 (height:derives G(Depth.tree(Public.V' B cap)(s 1)cu hu))
 (lookup_fee:le G hu(Converted.height a d))
 (before:derives G(TagPackets.ready_formula(Workspace.price B)(s 3)c full labels))
 (body:derives G(CutState.stored e(Insertion.label a y u)p hp))
 (body_fee:le G hp(Insertion.ceiling a h))
 (after:derives G(TagPackets.ready_formula(Public.Q B cap)(s 4)p raised marks))
 (offset:derives G(Schema.edge e(Succ Zero)(Succ Zero)full raised)):
 derives G(Eq lhs rhs).
Proof.
 pose(D:=Prepared.rows P).
 pose(s1:=Prepared.first P).
 pose(s2:=Prepared.second P).
 pose(stage:=Prepared.stage D s1 (Prepared.offsets P)).
 pose(seed:=Insertion.stored G e a stage).
 apply(Finish.compare D C (s:=s)(r:=r)(cu:=cu)(hu:=hu)(p:=p)(hp:=hp)
    (full:=full)(labels:=labels)(raised:=raised)(marks:=marks)
    s1 s2 seed(Prepared.shift_height P)(Prepared.cut_height P)).
 - exact(Prepared.observers (R:=R)(a:=a)(x:=x)(t:=t)(y:=y)(u:=u)(s:=s)(r:=r) s2 cu hu).
 - exact lookup.
 - exact height.
 - exact lookup_fee.
 - exact body.
 - exact body_fee.
 - exact before.
 - exact after.
 - exact offset.
Qed.
Print Assumptions compare.
