(** Assemble both completed adapters with exactly the remaining fourteen
    source ranks. The original beta rule has rank 11. *)
From ManuscriptFormationGraph Require CutFrames CutWalk RuleGraph.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedSource Require Endpoint.
From ManuscriptFundedReplay Require Rules Inputs.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition remaining:=Rules.other.
Theorem adapters (rest:remaining):CutWalk.adapters Frame.rel(Inputs.ambient Var).
Proof.
 intros G mode e v s k a ps Z extra;rewrite Inputs.applied in extra.
 assert(step:Rules.at_rule k).
 { destruct k;try solve[apply rest;discriminate].
   - exact(Rules.recovered false(fun G mode=>Endpoint.from_ready G false mode)).
   - exact(Rules.recovered true(fun G mode=>Endpoint.from_ready G true mode)). }
 exact(step G mode e v s a ps Z extra).
Qed.
Print Assumptions adapters.
