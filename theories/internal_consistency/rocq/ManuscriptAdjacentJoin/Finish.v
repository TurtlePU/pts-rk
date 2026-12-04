(** On the two actual replay boards, reuse the body key chosen by insertion
    as the physical source key for the observed cut. *)
From Stdlib Require Import List.
From ManuscriptAdjacentTransport Require Context AtCut.
From ManuscriptAnnotatedRetag Require Lift Cut.
From ManuscriptTransportCut Require Raw.
From ManuscriptTransportBoard Require Boards.
From ManuscriptMeasuredRebase Require Public Insertion Converted Splice Endpoint.
From ManuscriptMeasuredRoot Require Start.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptSourceSix Require VariableSelection.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptChangedDomain Require Newest.
From ManuscriptFormationGraph Require CutState.
From ManuscriptFormationHeight Require Depth.
From ManuscriptShiftSchema Require Schema.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation one := (Succ Zero).
Local Abbreviation slots := ManuscriptMeasuredRebase.Endpoint.slots.

Section Selected.
Context {G B R V H a d c h x T y u cap trace tags lhs rhs} {s r:env} {cu hu p hp full labels raised marks:term}
 (D:Public.inputs G B R V H a d c h x T y u)
 (C:Context.comparison G trace tags B cap a x lhs rhs).
Let W:=Workspace.price B.
Let e:=Lift.board W R a cap(s 0)(s 1)(s 2)(s 3)(s 4)(s 5).
Let b:=slots a x T y u.
Let z:=Cut.board(e 5)(e 6)cap cu hu b(r 0)(r 1)(r 2)(e 22)(r 4)(r 5)(r 6).
Context (first:derives G(Boards.first W cap s))
 (second:derives G(Boards.second W cap cap(Boards.share s r)))
 (seed:derives G(CutState.stored e(Insertion.seed a)(Insertion.key a)(Succ(a 8))))
 (insert_fee:le G(Insertion.ceiling a h)cap)(cut_fee:le G(Endpoint.fee a d h)cap)
 (observers:derives G(ManuscriptFullCutObserver.Tables.bank z))
 (lookup:derives G(row(e 5)(e 6)Tree[cu;Converted.operand a]))(height:derives G(Depth.tree(e 3)(e 4)cu hu))
 (lookup_fee:le G hu(Converted.height a d))
 (body:derives G(CutState.stored e(Insertion.label a y u)p hp))(body_fee:le G hp(Insertion.ceiling a h))
 (before:derives G(TagPackets.ready_formula W(s 3)c full labels))
 (after:derives G(TagPackets.ready_formula(e 5)(e 22)p raised marks))
 (offset:derives G(Schema.edge e one one full raised)).

Theorem compare:derives G(Eq lhs rhs).
Proof.
 pose(fst_models:=and_left _ _ _ first).
 pose(bundle:=and_left _ _ _(and_right _ _ _ first)).
 pose(tagger:=and_left _ _ _ bundle).
 pose(mid_tagger:=and_left _ _ _(and_right _ _ _ bundle)).
 pose(raw:=Raw.from_tables G B R V H a d c h x T y u cap(s 0)(s 1)(s 2)D fst_models).
 pose(actual:=Raw.at_keys G e a x T y u cu hu p hp raw lookup height body).
 pose(donor:=VariableSelection.from_tree G(e 5)(e 6)(e 22)cu(a 3)(binary StructuralCodes.GExtend(a 1)(a 4))
    (nc 0)(a 13)(and_left _ _ _ fst_models)mid_tagger lookup).
 pose(paid:=transitive _ _ _ _ (Splice.mono _ _ _ _ _ _ _ (reflexive G(Succ(a 8)))lookup_fee body_fee)cut_fee).
 pose(ctx:=and_right _ _ _ seed).
 pose(hcap:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(Succ(a 8))h)insert_fee).
 pose(l:=Context.original D C(s 3) full labels tagger before hcap).
 eapply ArithmeticEquality.transitivity;[exact l|apply ArithmeticEquality.symmetry].
 exact(AtCut.at_seed actual cap(r 0)(r 1)(r 2)(Insertion.key a)(Succ(a 8))
   (e 22)(r 4)(r 5)(r 6)Newest.fresh Newest.fresh raised marks
   (and_left _ _ _ second)(Raw.depth_room G(e 5)cap)paid observers
   (and_left _ _ _ donor)(and_left _ _ _ after)(and_left _ _ _ ctx)(and_right _ _ _ ctx)
   trace tags rhs(Context.world C)(Context.width C)(Context.depth_room C)(Context.clock C)(Context.level D C)(Context.right C)
   W R(s 3)c(a 3)(binary StructuralCodes.GExtend(a 1)(a 9))x T(a 2)full labels(e 23)(e 24)
   (Public.raw G B R V H a d c h x T y u D)tagger(Public.typed G B R V H a d c h x T y u D)
   (Site.ds(Public.site G B R V H a d c h x T y u D))(and_left _ _ _ before)
   (and_right _ _ _(and_right _ _ _ bundle))offset(eq_reflexivity _ _)).
Qed.
End Selected.
Print Assumptions compare.
