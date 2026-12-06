(** On the original rule 6 the operator and operand are the literal first
    and second children. Neither port requires an incoming child request. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutRequests CutBranches CutPlan CutState CutCollect CutCodomain CutSpine RuleGraph CutAppPorts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticClauseRenaming
 ArithmeticTypedVariable ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallSyntax.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rel:=(CutCodomain.relation CutFrames.opened).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Lemma label_bound G n D t A Q(bound:derives G(Le(tj n D t A)Q)):
 (derives G(Le t Q)*derives G(Le A Q))%type.
Proof. unfold tj,unary in bound.
 pose(right:=fun a b=>ArithmeticCallBounds.forget_successor G _ _(ArithmeticPairDeductions.right_bound G a b)).
 pose(last:=transitive _ _ _ _ (right D(pair_term t A))(transitive _ _ _ _ (right n(pair_term D(pair_term t A)))(transitive _ _ _ _ (right _ _)bound))).
 split;eapply transitive;[|exact last| |exact last];[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact(right t A)].
Qed.
Lemma child G mode e v s c w tape t A u B
 (state:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall i,i<13->derives G(Le(w i)(e 0)))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;tj(w 0)(w 1)t A]))
 (out:derives G(Le(tj(w 2)(w 3)u B)(e 0)))(fits:derives G(Le tape(e 0)))
 (subject:derives G(image mode e w t u))(classifier:derives G(image mode e w A B)):
 CutBranches.port G rel mode e v c(tj(w 0)(w 1)t A)(tj(w 2)(w 3)u B).
Proof.
 pose(orig:=label_bound _ _ _ _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 src)less)).
 pose(dst:=label_bound _ _ _ _ _ _ out).
 eapply CutAppPorts.typed;[exact state|exact setup|exact same|exact less|exact prefix| |exact src|exact out|exact fits|exact subject|exact classifier].
 intros i hi;do 13(destruct i as [|i];[apply room;lia|]).
 destruct i as [|[|[|[|[|[|i]]]]]];try lia;first[exact(fst orig)|exact(snd orig)|exact(fst dst)|exact(snd dst)|apply zero].
Qed.
Definition app_regs d D n A B f u y:env:=fun i=>nth i[d;D;n;Zero;A;B;f;u;y]Zero.
Definition goal_budget G e k a (fit:Workspace.small G a(e 7))
 (fee:derives G(Le(Workspace.price(e 7))(e 0))) i j (entry:nth_error(RuleGraph.kids k a)i=Some j):
 derives G(Le j(e 0)).
Proof.
 pose(paid:=Workspace.pay _ _ _ _ (RuleGraph.head_height k)fit);rewrite RuleGraph.head_sub in paid.
 pose(list_size:=transitive _ _ _ _ (ArithmeticCallBounds.call_field G Rule _ 2) (transitive _ _ _ _ paid fee)).
 clearbody list_size;clear paid.
 change (derives G(Le(codes(RuleGraph.kids k a))(e 0)))in list_size.
 revert i j entry list_size;induction (RuleGraph.kids k a) as [|x xs ih];intros [|i] j entry bound;try discriminate.
 - inversion entry;subst;eapply transitive;[|exact bound];apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
 - eapply ih;[exact entry|eapply transitive;[|exact bound];apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Theorem application G mode e v s w tape n m A B f u U A' B' f' u' U' ps
 (a:=app_regs(w 0)(w 1)n A B f u U)(a':=app_regs(w 2)(w 3)m A' B' f' u' U')
 (state:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall i,i<13->derives G(Le(w i)(e 0)))(tape_paid:derives G(Le tape(e 0)))
 (small:Workspace.small G a'(e 7))(fee:derives G(Le(Workspace.price(e 7))(e 0)))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids RuleGraph.application a))
 (fn:derives G(image mode e w f f'))(product:derives G(image mode e w(pi A B)(pi A' B')))
 (arg:derives G(image mode e w u u'))(dom:derives G(image mode e w A A')):
 forall i j,nth_error(RuleGraph.kids RuleGraph.application a')i=Some j->
 CutBranches.port G rel mode e v(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids RuleGraph.application a)i)j.
Proof.
 intros i j entry;pose(yfit:=goal_budget _ _ _ _ small fee i j entry).
 destruct i as [|[|i]];[| |destruct i;discriminate].
 all:inversion entry;subst j.
 - exact(child _ _ _ _ _ _ _ _ _ _ _ _ state setup same less prefix room(fst(rows 0 ltac:(cbn;lia)))yfit tape_paid fn product).
 - exact(child _ _ _ _ _ _ _ _ _ _ _ _ state setup same less prefix room(fst(rows 1 ltac:(cbn;lia)))yfit tape_paid arg dom).
Qed.
Print Assumptions application.
