(** A compact product trace already bounds the lifted environment. Its EnvShift
    and the old EnvScope suffice to construct the scoped extension in the
    temporary observer used for dependent application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticTypedModelSyntax ArithmeticScopeCarrier ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentMapScopeSyntax
 ArithmeticEnvironmentMapScope ArithmeticScopeConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers
 ArithmeticWorkerConstructionSetup ArithmeticFusedZeroSelection ArithmeticFusedZeroApplicationRoom
 ArithmeticJointApplicationBounds ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier
 ArithmeticFusedFutureFrameEntries ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax ArithmeticFusedTerminalCodomainRoom.
Module ArithmeticFusedTerminalCodomainLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation x s:=(ArithmeticFusedCapturedNumerics.carrier s).
Local Abbreviation pm:=ArithmeticStructuralCallBounds.pair_monotone.
Local Abbreviation scoped:=ArithmeticTypedEnvironmentSyntax.scoped.
Definition observer N:=ArithmeticEnvironmentNodesSetup.EnvironmentNodeParameters (syntax_bound N) (syntax_table N)
 (worker_bound N) (worker_table N) Zero Zero Zero Zero Zero.
Section Physical.
Context (G:list formula) (s:E.setup) (R T W I:term).
Let J:=ArithmeticTypedModelSyntax.instance (ArithmeticFusedReentryCarrier.terminal (x s)) R T W I.
Let bound:=worker_bound J.
Context (n k Env Y B Z:term) (MK:derives G (conditions (K s))) (MJ:derives G (conditions J))
 (sc:derives G (scoped (K s) n k Env)) (sh:derives G (ArithmeticSupportedLiftResult.shifted (K s) Env Y))
 (body:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (Succ n) (lift Y) B Z))
 (arity:derives G (Le (Succ k) (x s))).
Definition head:derives G (Le (ArithmeticEnvironmentMapScopeSyntax.head n (Succ k) (lift Y)) bound).
Proof.
 pose proof (ArithmeticFusedTerminalCodomainRoom.worker_carrier G s) as cover.
 assert (field:forall z,derives G (Le (Succ z) (Succ (worker_bound (K s))))->derives G (Le z (x s))).
 { intros z h;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact h|exact cover]. }
 pose proof (field _ (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
   [Zero;Succ n;lift Y;B;Z] 1 body)) as depth.
 pose proof (field _ (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
   [Zero;Succ n;lift Y;B;Z] 2 body)) as lifted.
 assert (tag:derives G (Le (ArithmeticTreeCodes.numeral 7) (x s))).
 { eapply transitive with (t:=invoke Maximum [n;k;Env]);[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|].
   apply field;exact (and_left _ _ _ sc). }
 pose (x0:=x s).
 eapply transitive with (t:=ArithmeticJointApplicationBounds.apply_limit x0).
 - eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   apply pm;[exact tag|apply pm;[exact depth|apply pm;[exact arity|apply pm;[exact lifted|apply zero]]]].
 - eapply transitive with (t:=ArithmeticJointApplicationBounds.limit x0);[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive with (t:=ArithmeticFusedZeroApplicationRoom.worker x0);[apply ArithmeticDigitBounds.extend_left|].
   unfold bound,J;change (derives G (Le (ArithmeticFusedZeroApplicationRoom.worker x0) (ArithmeticFusedReentryCarrier.terminal x0))).
   unfold ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick.
Defined.
Definition extension:derives G (scoped J (Succ n) (Succ k) (lift Y)).
Proof.
 pose (P:=observer J).
 assert (model:derives G (ArithmeticEnvironmentMapScopeSyntax.models P)).
 { apply and_intro;[exact (original_model _ _ MJ)|apply and_intro;[exact (worker_model _ _ MJ)|]].
   eapply transitive with (t:=invoke Scope [Succ (Add bound bound);bound]).
   - apply pm;[apply reflexive|apply pm;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticOrderDeductions.successor_right,reflexive]|apply reflexive]].
   - unfold P,observer,J,ArithmeticTypedModelSyntax.syntax_limit; eapply transitive;apply ArithmeticDigitBounds.extend_left. }
 pose proof (ArithmeticFusedTerminalCodomainRoom.compact_syntax G s R T W I) as cs.
 pose proof (ArithmeticFusedTerminalCodomainRoom.compact_worker G s R T W I) as cw.
 pose proof (ArithmeticTypedDestinationCarriers.worker G (K s) J ArithmeticHereditaryProgram.EnvScope [n;k;Env] MK MJ cs cw sc) as scoped0.
 pose proof (ArithmeticTypedDestinationCarriers.worker G (K s) J ArithmeticHereditaryProgram.EnvShift [Env;Y] MK MJ cs cw sh) as shifted0.
 eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ MJ)| | |exact head].
 - apply (ArithmeticEnvironmentMapScope.map_scoped G P Env n k Y model scoped0 shifted0).
   eapply transitive;[apply ArithmeticEnvironmentMapScopeSyntax.head_tail|exact head].
 - eapply (ArithmeticScopeConstructors.leaf _ true);[exact (original_model _ _ MJ)|exact (ArithmeticEnvironmentMapScope.natural_zero G P model)|
   apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
   eapply (ArithmeticEnvironmentMapScopeSyntax.entry_head G P n (Succ k) (lift Y));[exact model|exact head|].
   apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
Defined.
End Physical.
End ArithmeticFusedTerminalCodomainLift.
Print Assumptions ArithmeticFusedTerminalCodomainLift.extension.
