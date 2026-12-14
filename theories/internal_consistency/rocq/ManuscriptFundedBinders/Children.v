(** Install the operator-independent child ports. Each inner premise uses
    the left domain's extended context, including both sides of congruence. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppDescent CutAppChildren CutPlan CutBranches.
From ManuscriptFormationHeight Require DepthView.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedApplication Require Ports Issued.
From ManuscriptFundedStructural Require Ports.
From ManuscriptFundedBinders Require Shape Frame.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rel:=ManuscriptFundedFrame.Frame.rel.
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Local Abbreviation sort:=(unary TSort).
Section Ports.
Context {G:list formula}{mode:bool}{e v:env}{s:term}
 (ready:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0))).
Context {w:env}{tape m d D:term} (layer:Frame.layer G mode e w tape(v 6)m)
 (depth:derives G(Eq d(w 0)))(context:derives G(Eq D(w 1))).
Lemma typing c t A x B
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;tj d D t A]))(edge:derives G(DepthView.below(e 3)(e 4)c(v 2)))
 (address:derives G(Le(tj(w 2)(w 3)x B)(e 0)))(op:derives G(image mode e w t x))(ty:derives G(image mode e w A B)):
 CutBranches.port G rel mode e v c(tj d D t A)(tj(w 2)(w 3)x B).
Proof. destruct layer as [[[[tr fit] paid] num] ctx].
 exact(Issued.port _ _ _ _ _ _ _ _ _ ready setup same less
 (ManuscriptFundedApplication.Ports.child G mode e v w tape m d D t A x B c depth context less tr fit paid num ctx src edge address op ty)).
Qed.
Lemma equality c t u A x y B
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;ej d D t u A]))
 (address:derives G(Le(ej(w 2)(w 3)x y B)(e 0)))
 (op:derives G(image mode e w t x))(arg:derives G(image mode e w u y))(ty:derives G(image mode e w A B)):
 CutBranches.port G rel mode e v c(ej d D t u A)(ej(w 2)(w 3)x y B).
Proof. destruct layer as [[[[tr fit] paid] num] ctx].
 exact(ManuscriptFundedStructural.Ports.equality ready setup same less tr fit paid num ctx depth context t u A x y B src address op arg ty).
Qed.
End Ports.
Definition wire k i (w b:env):=if Nat.ltb i(Shape.inner_start k)then w else b.
Definition term_images G k mode (e w b a im:env):=forall i,4<=i<=Shape.last_term k->
 derives G(image mode e(wire k i w b)(a i)(im i)).
Theorem issue G k mode(e v:env)s(w a im:env) ps tape m dm l
 (b:=CutAppDescent.below w(a 3)dm l(a 4)(im 4))
 (next:=CutAppDescent.next_tape e w tape(a 3)dm l(a 4)(im 4))
 (new:=Shape.image_regs k a w m dm im)
 (ready:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (outer:Frame.layer G mode e w tape(v 6)m)(inner:Frame.layer G mode e b next(v 6)(Succ m))
 (d:derives G(Eq(a 0)(w 0)))(cx:derives G(Eq(a 1)(w 1)))
 (fit:Workspace.small G new(e 7))(fee:derives G(Le(Workspace.price(e 7))(e 0)))
 (kids:CutPlan.source_children G e v ps(RuleGraph.kids(Shape.rule k)a))
 (ims:term_images G k mode e w b a im)
 (low:derives G(image mode e w(sort(a(Shape.dom_grade k)))(sort(a(Shape.dom_grade k)))))
 (high:derives G(image mode e b(sort(a(Shape.fam_grade k)))(sort(a(Shape.fam_grade k))))):
 forall i j,nth_error(RuleGraph.kids(Shape.rule k)new)i=Some j->
 CutBranches.port G rel mode e v(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids(Shape.rule k)a)i)j.
Proof.
 pose(ext:=ArithmeticBinaryConstructors.binary_equal G GExtend _ (a 4) _ (a 4) cx(eq_reflexivity _ _)).
 intros i j idx;pose(p:=CutAppChildren.goal_budget G e(Shape.rule k)new fit fee i j idx).
 destruct k;destruct i as [|[|[|i]]];try (destruct i;discriminate);inversion idx;subst j.
 all:match goal with |-CutBranches.port _ _ _ _ _ (CutPlan.at_slot _ ?i) _ _=>destruct(kids i ltac:(cbn;lia))as [sr de]end.
 all:first[eapply(typing ready setup same less outer d cx)|eapply(equality ready setup same less outer d cx)|
  eapply(typing ready setup same less inner(eq_reflexivity G(a 3))ext)|eapply(equality ready setup same less inner(eq_reflexivity G(a 3))ext)].
 all:first[exact sr|exact de|exact p|exact low|exact high|
 exact(ims 4 ltac:(cbn;lia))|exact(ims 5 ltac:(cbn;lia))|exact(ims 6 ltac:(cbn;lia))|
 exact(ims 7 ltac:(cbn;lia))|exact(ims 8 ltac:(cbn;lia))].
Qed.
Print Assumptions issue.
