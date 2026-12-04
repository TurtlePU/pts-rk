(** The rows at the original parent and at each written child of its replay. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationGraph Require CutPlan RuleGraph MeasuredGraft.
From ManuscriptShiftInduction Require Replay Emit Selected.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Lemma original G X e v s op a ps (site:Replay.site G X e v s op a ps):
 derives G(fact(e 2)(Succ(e 1))Tree[RuleGraph.digit op a ps;RuleGraph.label op a]).
Proof.
 exact(two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (Replay.key site))
   (ArithmeticEquality.symmetry _ _ _ (Replay.label site))(and_left _ _ _(and_right _ _ _(Replay.ready site)))).
Qed.

Lemma written G Q R ps js i (inside:i<length js) (rows:MeasuredGraft.written G Q R ps js):
 derives G(fact R(Succ Q)Tree[nth i ps Zero;nth i js Zero]).
Proof.
 revert js i inside rows;induction ps as [|p ps IH];intros [|j js] [|i] inside rows;
   cbn[MeasuredGraft.written]in rows;cbn in inside;try lia;try contradiction.
 - exact(fst rows).
 - exact(IH js i ltac:(lia)(snd rows)).
Qed.

Lemma observed G K e op a b ps qs i (inside:i<length(RuleGraph.kids op b))
 (children:Emit.children G K e op a b ps qs)
 (typed:derives G(TagPackets.typed(CutPlan.at_slot(RuleGraph.kids op a)i))):
 derives G(RoundLogic.call K[nth i ps Zero;nth i(RuleGraph.kids op a)Zero;
   nth i qs Zero;nth i(RuleGraph.kids op b)Zero]e).
Proof.
 exact(imp_elim _ _ _ (children i _ (nth_error_nth' _ Zero inside))typed).
Qed.
Print Assumptions observed.
