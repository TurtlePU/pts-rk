(** The existing reset budget strictly increases the source normal carrier.
    It cannot be discharged by feeding final-model child typings back into
    that same final model. This is a property of these literal budget terms,
    not an impossibility result for rank-one normalization. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticScopeCarrier
 ArithmeticFusedZeroSelection ArithmeticFusedZeroObserved ArithmeticFusedRankOneBeta ArithmeticFusedDataEnvironment.
Module ArithmeticFusedRankOneRoomOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition scope_strict G B:derives G (Le (Succ B) (ArithmeticScopeCarrier.scope_limit B)).
Proof.
 unfold ArithmeticScopeCarrier.scope_limit,ArithmeticCheckerProgram.invoke,ArithmeticCheckerProgram.tuple_term.
 eapply transitive;[apply ArithmeticPairDeductions.left_bound|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition ceiling_strict G O K k C n D E L:
 derives G (Le (Succ (normal_bound O)) (ArithmeticFusedZeroObserved.ceiling O K k C n D E L)).
Proof.
 eapply transitive;[apply successor_monotone;apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply (scope_strict G (Add (normal_bound O) (syntax_bound O)))|].
 eapply transitive with (t:=ArithmeticFusedZeroSelection.terminal_size O K k C n D E L).
 - unfold ArithmeticFusedZeroSelection.terminal_size;ArithmeticFusedZeroSelection.pick.
 - unfold ArithmeticFusedZeroObserved.ceiling;ArithmeticFusedZeroSelection.pick.
Defined.
Definition normal_strict G O K N n D Ann t A C U
 (room:derives G (ArithmeticFusedRankOneBeta.room O K N n D Ann t A C U)):
 derives G (Le (Succ (normal_bound O)) (normal_bound N)).
Proof.
 eapply transitive;[|exact (and_right _ _ _ (and_right _ _ _ room))].
 eapply transitive;[apply (ceiling_strict G O K (Succ n) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend D A) n D
  (ArithmeticFusedRankOneBeta.maximum_env n U) (ArithmeticFusedDataEnvironment.limit n D A U))|].
 unfold ArithmeticFusedRankOneBeta.expense,ArithmeticFusedRankOneBeta.worker;ArithmeticFusedZeroSelection.pick.
Defined.
Definition no_reentry G O K N n D Ann t A C U
 (back:derives G (Le (normal_bound N) (normal_bound O)))
 (room:derives G (ArithmeticFusedRankOneBeta.room O K N n D Ann t A C U)):derives G Bot.
Proof.
 eapply imp_elim;[apply successor_impossible|].
 eapply transitive;[exact (normal_strict G O K N n D Ann t A C U room)|exact back].
Defined.
End ArithmeticFusedRankOneRoomOrder.
Print Assumptions ArithmeticFusedRankOneRoomOrder.normal_strict.
Print Assumptions ArithmeticFusedRankOneRoomOrder.no_reentry.
