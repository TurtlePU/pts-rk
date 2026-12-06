(** One pass supplies both scheduled preservation and the packet used for
    descent. Source elaboration is the remaining argument at the trace endpoint. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCutCheckerTrace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Accepted.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptOuterService Require Round Descent.
From ManuscriptOuterComplete Require Walk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic.

Theorem selected : ManuscriptOuterService.Round.produce.
Proof.
 intros G e n D E old s marks T g x y count models funding incoming pass.
 exact (Walk.run G e n D E old s marks T g x y count funding models incoming pass).
Qed.

Theorem preserve : Actions.preserve_positive.
Proof. exact (ManuscriptOuterService.Round.preserve selected). Qed.

Theorem service : HitTyping.service (RoundBudget.funding Var).
Proof. exact (Descent.service selected). Qed.

Theorem lower : Actions.lower_peak.
Proof. exact (Accepted.lower service). Qed.

Theorem from_elaboration (source : TraceEndpoint.elaborates) :
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (TraceEndpoint.from_elaboration source preserve service). Qed.

Print Assumptions selected.
Print Assumptions preserve.
Print Assumptions service.
Print Assumptions lower.
Print Assumptions from_elaboration.
