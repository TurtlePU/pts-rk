(** A uniform numeric guard for both original annotated binder clauses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram
 ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticStandardBetaBounds.
Module ArithmeticFusedZeroBinderRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition large H:=Add H (Add (binary TPi H H) (binary TLam H H)).
Definition worker H:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;H;H;H;large H].
Definition normal H C:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [H;C;large H;large H].
Definition plain G H t (B:derives G (Le t H)):derives G (Le t (large H)).
Proof. eapply transitive;[exact B|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition pi G H t u (T:derives G (Le t H)) (U:derives G (Le u H)):derives G (Le (binary TPi t u) (large H)).
Proof. eapply transitive;[exact (ArithmeticStandardBetaBounds.binary_monotone G TPi t u H H T U)|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition lam G H t u (T:derives G (Le t H)) (U:derives G (Le u H)):derives G (Le (binary TLam t u) (large H)).
Proof. eapply transitive;[exact (ArithmeticStandardBetaBounds.binary_monotone G TLam t u H H T U)|].
 eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition replacing G N H n E t v (W:derives G (Le (worker H) (worker_bound N)))
 (BN:derives G (Le n H)) (BE:derives G (Le E H)) (BT:derives G (Le t H)) (BV:derives G (Le v (large H))):
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;n;E;t;v]) (worker_bound N)).
Proof.
 eapply transitive;[|exact W]. unfold worker,ArithmeticHereditaryProgram.query,invoke.
 do 2 (apply pair_monotone;[apply reflexive|]).
 apply pair_monotone;[exact BN|apply pair_monotone;[exact BE|apply pair_monotone;[exact BT|apply pair_monotone;[exact BV|apply reflexive]]]].
Defined.
Definition typing G Q H C n D t v (W:derives G (Le (normal H C) (normal_bound Q)))
 (BN:derives G (Le n H)) (BE:derives G (Le D C)) (BT:derives G (Le t (large H))) (BV:derives G (Le v (large H))):
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;t;v]) (normal_bound Q)).
Proof.
 eapply transitive;[|exact W]. unfold normal,ArithmeticNormalizedProgram.query,invoke.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BN|apply pair_monotone;[exact BE|apply pair_monotone;[exact BT|apply pair_monotone;[exact BV|apply reflexive]]]]].
Defined.
End ArithmeticFusedZeroBinderRoom.
Print Assumptions ArithmeticFusedZeroBinderRoom.replacing.
Print Assumptions ArithmeticFusedZeroBinderRoom.typing.
