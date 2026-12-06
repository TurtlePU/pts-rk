(** Each issued application child retains the same tape and certified
    target context. Its source code and height edge come from that slot. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedSourceApplicationRules
 ArithmeticTermTowerBounds ArithmeticCallBounds.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require DepthView.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppPorts CutAppChildren CutPlan CutBranches CutCodomain CutRequests RuleGraph.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rel:=(CutCodomain.relation CutFrames.opened).
Record issued G mode (e v:env) tape c j y:Type:={
 registers:env;
 depth:term;
 fields:forall i,i<19->derives G(Le(registers i)(e 0));
 number:derives G(row e Natural[registers 2;depth]);
 context_row:derives G(row e Context[depth;registers 3]);
 source:derives G(fact(e 2)(Succ(e 1))Tree[c;j]);
 below:derives G(DepthView.below(e 3)(e 4)c(v 2));
 target_bound:derives G(Le y(e 0));
 tape_bound:derives G(Le tape(e 0));
 trace:derives G(CutFrames.traces mode e registers tape(v 6));
 actions:derives G(CutFrames.syntax mode e registers j y)
}.
Definition original G mode e v s tape c j y
 (state:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (issued_row:issued G mode e v tape c j y):CutBranches.port G rel mode e v c j y.
Proof.
 destruct issued_row as [w m fields num ctx src edge out paid prefix syntax].
 exact(CutAppPorts.port G mode e v s c j y tape state setup same src less out paid
 (CutFrames.request G mode e w tape j y(v 6)fields prefix syntax)).
Defined.
Definition child G mode e v w tape m d D t A u B c
 (j:=tj d D t A)(y:=tj(w 2)(w 3)u B)
 (d_eq:derives G(Eq d(w 0)))(D_eq:derives G(Eq D(w 1)))
 (less:derives G(Le(e 1)(e 0)))(prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall i,i<13->derives G(Le(w i)(e 0)))(paid:derives G(Le tape(e 0)))
 (nrow:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(edge:derives G(DepthView.below(e 3)(e 4)c(v 2)))
 (address:derives G(Le y(e 0)))(subj:derives G(image mode e w t u))(ty:derives G(image mode e w A B)):
 issued G mode e v tape c j y.
Proof.
 pose(fits:=CutAppChildren.label_bound _ _ _ _ _ _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 src)less)).
 pose(dst:=CutAppChildren.label_bound _ _ _ _ _ _ address).
 refine(Build_issued _ _ _ _ _ _ _ _ (CutAppPorts.terms w t A u B)m _ nrow ctx src edge address paid _ _).
 - intros i hi;do 13(destruct i as [|i];[apply room;lia|]).
   destruct i as [|[|[|[|[|[|i]]]]]];try lia;first[exact(fst fits)|exact(snd fits)|exact(fst dst)|exact(snd dst)|apply zero].
 - destruct mode;exact prefix.
 - apply or_right,or_left, and_intro;[apply ArithmeticTypedSourceApplicationRules.tj_equal;first[exact d_eq|exact D_eq|apply eq_reflexivity]|].
   exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ subj ty)).
Defined.
Definition fresh (w:env) m A B f u:=CutAppChildren.app_regs(w 2)(w 3)m A B f u(w 17).
Theorem both G mode e v w a tape ps m A B f u
 (new:=fresh w m A B f u)
 (d_eq:derives G(Eq(a 0)(w 0)))(D_eq:derives G(Eq(a 1)(w 1)))
 (less:derives G(Le(e 1)(e 0)))(prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall i,i<13->derives G(Le(w i)(e 0)))(paid:derives G(Le tape(e 0)))
 (nrow:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (small:Workspace.small G new(e 7))(fee:derives G(Le(Workspace.price(e 7))(e 0)))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids RuleGraph.application a))
 (fn:derives G(image mode e w(a 6)f))(prod:derives G(image mode e w(pi(a 4)(a 5))(pi A B)))
 (arg:derives G(image mode e w(a 7)u))(dom:derives G(image mode e w(a 4)A)):
 forall i j,nth_error(RuleGraph.kids RuleGraph.application new)i=Some j->
 issued G mode e v tape(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids RuleGraph.application a)i)j.
Proof.
 intros i j entry;pose(out:=CutAppChildren.goal_budget G e _ _ small fee i j entry).
 destruct i as [|[|i]];[| |destruct i;discriminate];inversion entry;subst j.
 - destruct(rows 0 ltac:(cbn;lia))as [src edge];exact(child _ mode e v w tape m _ _ _ _ _ _ _ d_eq D_eq less prefix room paid nrow ctx src edge out fn prod).
 - destruct(rows 1 ltac:(cbn;lia))as [src edge];exact(child _ mode e v w tape m _ _ _ _ _ _ _ d_eq D_eq less prefix room paid nrow ctx src edge out arg dom).
Qed.
Print Assumptions both.
