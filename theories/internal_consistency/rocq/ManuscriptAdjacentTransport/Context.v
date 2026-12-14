(** Compare both replay outputs in the trace selected by the original binder. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRebase Require Public.
From ManuscriptMeasuredRoot Require Start Root.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFullCutApplication Require Choices Compare.
From ManuscriptLookupFull Require Rows.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticModelCarrier ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).

Record comparison G t tags B cap (a:env) x lhs rhs:=Compare {
 world:Agreement.trace G t tags;
 left:Agreement.occurrence G t tags(a 3)(ext(a 1)(a 9))x lhs;
 right:Agreement.occurrence G t tags(a 3)(ext(a 1)(a 4))x rhs;
 width:le G(Start.raw_width(Public.Q B cap)cap)(t 0);
 clock:le G cap(t 8)
}.
Arguments world {_ _ _ _ _ _ _ _ _} _.
Arguments left {_ _ _ _ _ _ _ _ _} _.
Arguments right {_ _ _ _ _ _ _ _ _} _.
Arguments width {_ _ _ _ _ _ _ _ _} _.
Arguments clock {_ _ _ _ _ _ _ _ _} _.
Lemma move G J f t tags B cap a x lhs rhs(m:mv G J f)(C:comparison G t tags B cap a x lhs rhs):
 comparison J(act f t)(rn f tags)(rn f B)(rn f cap)(act f a)(rn f x)(rn f lhs)(rn f rhs).
Proof.
 pose(l:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ m(left C)).
 pose(r:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ m(right C)).
 rewrite ArithmeticBinaryConstructors.binary_rename in l,r.
 pose proof(m _ (width C))as w;cbn [rename_formula]in w;rewrite Root.q_ren,Public.q_ren in w.
 exact(Compare _ _ _ _ _ _ _ _ _ (Grade.trace_move _ _ _ _ _ m(world C))l r w(m _ (clock C))).
Qed.

Section Chosen.
Context {G t tags B R V H a d c h x T y u cap lhs rhs}
 (D:Public.inputs G B R V H a d c h x T y u)
 (C:comparison G t tags B cap a x lhs rhs).
Let W:=Workspace.price B.
Lemma initial_room:le G W(t 0).
Proof.
 eapply transitive;[|exact(width C)].
 assert(big:forall W k,le G W(ManuscriptFundedBoard.Board.Q W k)).
 { intros W' k;eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|apply ArithmeticAdditionCancellation.extend_right]. }
 exact(transitive _ _ _ _ (big W cap)(big (Public.Q B cap) _)).
Qed.
Lemma depth_room:le G(Start.depth_width(Public.Q B cap)cap)(t 18).
Proof.
 eapply transitive;[apply(ArithmeticTermTowerBounds.monotone 256);exact(width C)|].
 do 7 eapply and_right;exact(Agreement.entry _ _ _ (world C)).
Qed.
Lemma level:derives G(fact(t 1)(Succ(t 0))Natural[a 3;Succ(a 2)]).
Proof.
 pose(src:=Public.raw G B R V H a d c h x T y u D).
 pose(res:=and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _(world C)))).
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ initial_room src(Resources.original _ _ res)
   (Site.ds(Public.site G B R V H a d c h x T y u D))).
Qed.
Theorem original K full marks (tagger:derives G(Rows.tags W K))
 (row:derives G(TagPackets.ready_formula W K c full marks))(hcap:le G h cap):derives G(Eq lhs full).
Proof.
 pose(src:=Public.raw G B R V H a d c h x T y u D).
 pose(dim:=Public.dim G B R V H a d c h x T y u D).
 pose(tree:=Public.typed G B R V H a d c h x T y u D).
 pose(ht:=Public.height G B R V H a d c h x T y u D).
 assert(vw:le G V(t 18)).
 { eapply transitive;[exact(Public.depth_room G B R V H a d c h x T y u D)|].
   eapply transitive;[exact initial_room|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|].
   do 7 eapply and_right;exact(Agreement.entry _ _ _ (world C)). }
 pose(actual:=Compare.occurrence G t tags W R V H(a 3)(ext(a 1)(a 9))x T cap c h K full marks
   (world C)src dim initial_room vw(clock C)
   (and_intro _ _ _ (and_intro _ _ _ tree(and_intro _ _ _ ht hcap))(and_intro _ _ _ tagger row))).
 exact(Agreement.wires _ _ _ _ _ _ _ _ _ (world C)level(left C)actual).
Qed.
End Chosen.
Print Assumptions original.
