(** The bounded identity name also bounds the actual singleton environment
    code. The source checker prices the four original coordinates directly. *)
From Stdlib Require Import Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticFusedOuterRootPriceArithmetic ArithmeticFusedIdentityLimit
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedContractedPriceSingle ArithmeticTypedSingleModelLimits ArithmeticTypedSingleSetup.
Module ArithmeticFusedContractedPriceCoordinates.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Opaque iterate height.
Local Abbreviation ext:=(binary GExtend).
Definition source P n D A U v:=And (Le (syntax_bound P) v)(And (Le (normal_bound P) v)(And (Le n v)(And (Le D v)(And (Le A v)(Le U v))))).
Lemma source_ren P n D A U v f:rename_formula f (source P n D A U v)=source (rename_parameters f P)(rename_term f n)(rename_term f D)(rename_term f A)(rename_term f U)(rename_term f v).
Proof. reflexivity. Qed.
Definition environment G v n name0 U (bn:derives G (Le n v))(bu:derives G (Le U v))(bi:derives G (Le name0 (ArithmeticFusedIdentityLimit.bound n))):
 derives G (Le (ext name0 U)(iterate 1000 v)).
Proof.
 assert (b:ArithmeticFusedOuterRootPriceArithmetic.level G v (ArithmeticFusedIdentityLimit.bound n) 80) by
 (ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(v) constr:(ArithmeticFusedIdentityLimit.bound n) constr:(80)
 [(constr:(n),constr:(0),constr:(bn))]).
 assert (i:ArithmeticFusedOuterRootPriceArithmetic.level G v name0 80) by (exact (transitive G _ _ _ bi b)).
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(v) constr:(ext name0 U) constr:(1000)
 [(constr:(name0),constr:(80),constr:(i));(constr:(U),constr:(0),constr:(bu))].
Defined.
Definition coordinates n D A E e x:=And (Le n x)(And (Le D x)(And (Le A x)(And (Le E x)(Le e x)))).
Local Transparent iterate.
Definition widened G x v (b:derives G (Le x v)):derives G (Le x (iterate 1000 v)).
Proof. ltac1:(eapply transitive;[exact b|apply (height_monotone 0 1000),Nat.le_0_l]). Defined.
Definition paid G P n D A U v name0 (src:derives G (source P n D A U v))(bound:derives G (Le name0 (ArithmeticFusedIdentityLimit.bound n))):
 derives G (coordinates n D A (ext name0 U) Zero (iterate 1000 v)).
Proof.
 ltac1:(pose (v1:=and_right _ _ _ (and_right _ _ _ src));pose (bn:=and_left _ _ _ v1);
 pose (v2:=and_right _ _ _ v1);pose (v3:=and_right _ _ _ v2);
 unfold coordinates;repeat apply and_intro;[apply widened;exact bn|apply widened;exact (and_left _ _ _ v2)|apply widened;exact (and_left _ _ _ v3)|
 eapply environment;[exact bn|exact (and_right _ _ _ v3)|exact bound]|apply zero]).
Defined.
End ArithmeticFusedContractedPriceCoordinates.
Print Assumptions ArithmeticFusedContractedPriceCoordinates.paid.
