(** Keep the clause, guards, fresh registers and literal child slots selected
    by the original planner.  Only the replay predecessor and donor height
    change when that plan is executed. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFormationGraph Require CutRequests CutBranches CutPlan CutState RuleGraph.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation board := Planning.board.
Local Abbreviation req := Planning.request.
Lemma aligned f e E (eqv:Across.agrees E(board e)):
 Across.agrees(act f E)(board(act f e)).
Proof. intro i;unfold act at 1;rewrite eqv;apply Planning.moved. Qed.

Lemma seek G mode e E c j h y p A k (eqv:Across.agrees E(board e))
 (port:CutRequests.seek G Frame.rel mode E c j h y p A k):
 CutRequests.seek G req mode e c j h y p A k.
Proof.
 intros Z use;apply(port Z);intros J f tape move;cbv zeta;intros fit link.
 apply(use J f tape move).
 - intros i ok;specialize(fit i ok);unfold act in fit.
   rewrite (eqv 0) in fit;exact fit.
 - rewrite Planning.frame;unfold CutRequests.match_frame in *;
   erewrite <-RoundLogic.call_ext;[exact link|apply aligned,eqv].
Qed.

Lemma reheight G mode e c j h h' y p A k (room:le G h'(e 0))
 (port:CutRequests.seek G req mode e c j h y p A k):CutRequests.seek G req mode e c j h' y p A k.
Proof.
 intros Z use;apply(port Z);intros J f tape move;cbv zeta;intros fit link.
 apply(use J f tape move);[|exact link].
 intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia.
 all:first[exact(move _ room)|match goal with
 | |- derives _ (Le ((CutRequests.fields _ _ _ _ _ _ _ _) ?i) _) => exact(fit i idx) end].
Qed.

Theorem plan G mode e v s t k a ps (clock:derives G(Planning.choice s t))(height:le G(e 11)(e 0))
 (selected:CutPlan.plan G Frame.rel mode(board e)v(Planning.inflate(e 1)s)k a ps):
 CutPlan.plan G req mode e v s k a ps.
Proof.
 destruct selected as [kind eq|fresh pred before label limits guards checks ports|cut var ctx pick].
 - exact(CutPlan.Base _ _ _ _ _ _ _ _ _ kind eq).
 - refine(CutPlan.Replay G req mode e v s k a ps fresh t
     (Planning.predecessor _ _ _ _ _ clock before)label limits guards checks _).
   intros i j idx J f h m edge measured.
   apply(seek _ _ _ (act f(board e)));[exact(Planning.moved e f)|].
   exact(ports i j idx J f h m edge measured).
 - refine(CutPlan.Selected _ _ _ _ _ _ _ _ _ cut var ctx _).
   intros J f h m edge measured.
   destruct(pick J f h m edge measured)as [request donor].
   split;[apply(seek _ _ _ _ _ _ _ _ _ _ _ (Planning.moved e f) request)|].
   intros K g p kh move stored fit.
   apply(reheight _ _ _ _ _ (rn g(rn f(e 9))) _ _ _ _ _ (move _ (m _ height))).
   apply(seek _ _ _ (act g(act f(board e))));[exact(aligned g _ _ (Planning.moved e f))|].
   exact(donor K g p kh move stored fit).
Qed.
Print Assumptions plan.
