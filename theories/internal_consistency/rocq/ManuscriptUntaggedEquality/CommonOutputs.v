(** Compare completed computations from independently sized checkers.
    The common tables are used only to deduce equality of the numbers. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require StageModels.
From ManuscriptArithmeticTyping Require ErasureFunction TypingProgram TypingViews.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptSignedShift Require Allocated.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSubstitutionFunctionality
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation original W R:= (model W R(Succ W)).
Local Abbreviation six V H W R:= (TypingProgram.model V R(Succ W)H).
Definition move_code G V H W R T K U P xs
 (raw:derives G(original W R))(old:derives G(six V H W R))
 (dst:derives G(original U P))(new:derives G(six T K U P))
 (rw:derives G(Le W U))(vw:derives G(Le V T))(src:derives G(fact H(Succ V)Code xs)):
 derives G(fact K(Succ T)Code xs).
Proof.
 eapply (Bank.copy_fact _ TypingProgram.program);[exact vw|apply ArithmeticSuccessorDeductions.successor_monotone,rw|
 exact(ArithmeticModelCarrier.original_included _ _ _ _ _ rw raw dst)|exact old|exact new|exact src].
Qed.
Theorem erasure G W R V H U P T K n m t a b
 (raw:derives G(original W R))(old:derives G(six V H W R))
 (dst:derives G(original U P))(new:derives G(six T K U P))
 (left:derives G(fact H(Succ V)Code[n;t;a]))(right:derives G(fact K(Succ T)Code[m;t;b])):
 derives G(Eq a b).
Proof.
 eapply(StageModels.open_group G (Add W U) 1 (fun _=>Add V T));intros J f move F tables M.
 pose(raw':=StageModels.raw_model _ _ _ _ _ _ M). pose(six':=snd(StageModels.members _ _ _ _ _ _ M 0 ltac:(lia))).
 pose proof(move _ raw)as r;pose proof(move _ dst)as p;rewrite model_rename in r,p.
 pose proof(move _ old)as o;pose proof(move _ new)as d;rewrite TypingViews.model_ren in o,d.
 pose proof(move _ left)as l;pose proof(move _ right)as h;rewrite fact_rename in l,h.
 eapply ErasureFunction.unique;[exact six'|exact raw'| |].
 - eapply move_code;[exact r|exact o|exact raw'|exact six'|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right|exact l].
 - eapply move_code;[exact p|exact d|exact raw'|exact six'|apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left|exact h].
Qed.
Theorem substitution G W R U P k u t a b (old:derives G(original W R))(dst:derives G(original U P))
 (left:derives G(fact R(Succ W)Substitute[k;u;t;a]))(right:derives G(fact P(Succ U)Substitute[k;u;t;b])):
 derives G(Eq a b).
Proof.
 eapply(Allocated.raw_table G (Add W U));intros J f m T small common.
 pose proof(m _ old)as r;pose proof(m _ dst)as p;rewrite model_rename in r,p.
 pose proof(m _ left)as l;pose proof(m _ right)as h;rewrite fact_rename in l,h.
 eapply ArithmeticSubstitutionFunctionality.substitution_unique;[exact common| |].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|exact r|exact common|exact l].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticDigitBounds.extend_left|exact p|exact common|exact h].
Qed.
Print Assumptions erasure.
Print Assumptions substitution.
