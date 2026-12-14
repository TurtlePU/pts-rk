(** One input allowance pays all sibling outputs and literal heads of a
    rank-zero application. The two occurrences of a bound product or
    application are the actual original binary constructor codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticNormalizedProgram
 ArithmeticFusedZeroHead ArithmeticScopeCarrier ArithmeticFusedZeroOutput ArithmeticFusedZeroBinderFrame
 ArithmeticUniformRawReplacement ArithmeticFusedZeroTypedApplication ArithmeticJointApplicationBounds ArithmeticStandardBetaBounds.
Module ArithmeticFusedZeroApplicationRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition size:=ArithmeticUniformRawReplacement.size.
Definition replacement tag r n E t u a b:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;binary tag t u;binary tag a b].
Definition worker H:=Add (replacement TPi Zero H H H H H H) (ArithmeticJointApplicationBounds.limit H).
Definition normal H:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [H;H;binary TApp H H;H].
Definition context A n k E:=And (Le n A) (And (Le k A) (Le E A)).
Definition scope_room G A W (R:derives G (Le (size A) W)):derives G (Le (ArithmeticScopeCarrier.scope_limit A) W).
Proof.
 pose proof (ArithmeticUniformRawReplacement.data_cover G A) as C.
 eapply transitive;[eapply ArithmeticScopeCarrier.field_limit;exact C|eapply ArithmeticFusedZeroBinderFrame.scope_room;exact R].
Defined.
Definition data_cover G A:derives G (Le A (size A)).
Proof. eapply ArithmeticScopeCarrier.carrier_bound;apply scope_room,reflexive. Defined.
Definition scope G N A n t (MN:derives G (conditions N)) (R:derives G (Le (size A) (syntax_bound N)))
 (BN:derives G (Le n A)) (BT:derives G (Le t A)) (H:derives G (ArithmeticHereditaryNormalSyntax.normal N n t)):
 derives G (fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;t]).
Proof. eapply ArithmeticFusedZeroTypedApplication.source_scope;[exact MN|exact H|].
 eapply ArithmeticScopeCarrier.head_bound;[eapply scope_room;exact R|exact BN|exact BT]. Defined.
Definition field G N A n k E t v (MN:derives G (conditions N)) (SX:derives G (Le (size A) (syntax_bound N)))
 (W:derives G (Le (size A) (worker_bound N))) (C:derives G (context A n k E))
 (BT:derives G (Le t A)) (NT:derives G (ArithmeticHereditaryNormalSyntax.normal N k t))
 (ES:derives G (scoped N n k E)) (RF:derives G (replaced N Zero n E t v)):derives G (Le v (size A)).
Proof.
 eapply (ArithmeticFusedZeroOutput.bound G N A n k E t v).
 apply and_intro.
 - apply and_intro;[exact (original_model _ _ MN)|apply and_intro;[exact (worker_model _ _ MN)|apply and_intro;[exact ES|apply and_intro]]].
   + eapply scope;[exact MN|exact SX|eapply and_left;eapply and_right;exact C|exact BT|exact NT].
   + apply and_intro;[eapply and_left;exact C|apply and_intro;[eapply and_left;eapply and_right;exact C|apply and_intro;[do 2 eapply and_right;exact C|exact BT]]].
 - apply and_intro;[exact RF|apply and_intro;assumption].
Defined.
Definition product G N H n E A B X Z
 (W:derives G (Le (worker H) (worker_bound N))) (bn:derives G (Le n H)) (be:derives G (Le E H))
 (ba:derives G (Le A H)) (bb:derives G (Le B H)) (bx:derives G (Le X H)) (bz:derives G (Le Z H)):
 derives G (Le (replacement TPi Zero n E A B X Z) (worker_bound N)).
Proof.
 eapply transitive;[|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact W]].
 unfold replacement,ArithmeticHereditaryProgram.query,invoke.
 do 2 (apply pair_monotone;[apply reflexive|]).
 apply pair_monotone;[exact bn|apply pair_monotone;[exact be|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]].
 - apply ArithmeticStandardBetaBounds.binary_monotone;assumption.
 - apply ArithmeticStandardBetaBounds.binary_monotone;assumption.
Defined.
Definition application G N H n E f u F U
 (W:derives G (Le (worker H) (worker_bound N))) (bn:derives G (Le n H)) (be:derives G (Le E H))
 (bf:derives G (Le f H)) (bu:derives G (Le u H)) (bF:derives G (Le F H)) (bU:derives G (Le U H)):
 derives G (And (Le (ArithmeticFusedZeroHead.application_head N Zero n F U) (worker_bound N))
 (Le (replacement TApp Zero n E f u F U) (worker_bound N))).
Proof.
 assert (C:derives G (Le (ArithmeticJointApplicationBounds.limit H) (worker_bound N))) by
 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact W]).
 assert (R:derives G (Le (binary TApp F U) (ArithmeticJointApplicationBounds.node H))) by
 (apply ArithmeticJointApplicationBounds.node_bound;assumption).
 apply and_intro;eapply transitive;[|exact C| |exact C].
 - apply ArithmeticJointApplicationBounds.apply_bound;[apply zero|exact bn|exact bF|exact bU|exact R].
 - apply ArithmeticJointApplicationBounds.replace_bound;[apply zero|exact bn|exact be|exact bf|exact bu|exact R].
Defined.
Definition typing_head G Q H n D F U V (C:derives G (Le (normal H) (normal_bound Q)))
 (bn:derives G (Le n H)) (bd:derives G (Le D H)) (bf:derives G (Le F H)) (bu:derives G (Le U H)) (bv:derives G (Le V H)):
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;binary TApp F U;V]) (normal_bound Q)).
Proof.
 eapply transitive;[|exact C]. unfold normal,ArithmeticNormalizedProgram.query,invoke.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact bn|apply pair_monotone;[exact bd|apply pair_monotone]]].
 - apply ArithmeticStandardBetaBounds.binary_monotone;assumption.
 - apply pair_monotone;[exact bv|apply reflexive].
Defined.
End ArithmeticFusedZeroApplicationRoom.
Print Assumptions ArithmeticFusedZeroApplicationRoom.field.
Print Assumptions ArithmeticFusedZeroApplicationRoom.product.
Print Assumptions ArithmeticFusedZeroApplicationRoom.application.
