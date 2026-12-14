(** Literal tagged constructors in the derived mass carrier. Tag masses can
    be reused from an input decomposition or constructed directly. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassBudget.
Module ArithmeticReadbackMassConstructors.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram
 ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier.

Definition join a b:=Succ (Add a b).
Definition unary_mass z a:=join z a.
Definition binary_mass z a b:=join z (join a b).
Lemma join_rename a b f : rename_term f (join a b)=join (rename_term f a) (rename_term f b).
Proof. reflexivity. Qed.
Lemma join_subst a b f : subst_term f (join a b)=join (subst_term f a) (subst_term f b).
Proof. reflexivity. Qed.
Definition join_left G a b : derives G (Le a (join a b)).
Proof. apply successor_right,ArithmeticAdditionCancellation.extend_right. Defined.
Definition join_right G a b : derives G (Le b (join a b)).
Proof. apply successor_right,ArithmeticDigitBounds.extend_left. Defined.
Definition tag_fact G C H tag (HM:derives G (model (carrier C) H))
 (HB:derives G (Le (Succ (atom tag)) (mass_limit C))) :
 derives G (fact (carrier C) H (atom tag) (Succ (atom tag))).
Proof. exact (ArithmeticReadbackMassCarrier.opaque G C H (atom tag) HM HB). Defined.
Definition unary G C H tag x z a (HM:derives G (model (carrier C) H))
 (HZ:derives G (fact (carrier C) H (atom tag) z))
 (HX:derives G (fact (carrier C) H x a))
 (HB:derives G (Le (unary_mass z a) (mass_limit C))) :
 derives G (fact (carrier C) H (ArithmeticCheckerProgram.unary tag x) (unary_mass z a)).
Proof. exact (ArithmeticReadbackMassCarrier.pair G C H (atom tag) x z a HM HZ HX HB). Defined.
Definition binary G C H tag x y z a b (HM:derives G (model (carrier C) H))
 (HZ:derives G (fact (carrier C) H (atom tag) z))
 (HX:derives G (fact (carrier C) H x a)) (HY:derives G (fact (carrier C) H y b))
 (HB:derives G (Le (binary_mass z a b) (mass_limit C))) :
 derives G (fact (carrier C) H (ArithmeticCheckerProgram.binary tag x y) (binary_mass z a b)).
Proof.
 apply unary with (z:=z);[exact HM|exact HZ| |exact HB].
 apply ArithmeticReadbackMassCarrier.pair;[exact HM|exact HX|exact HY|].
 eapply transitive;[apply join_right|exact HB].
Defined.
Definition new_unary G C H tag x a (HM:derives G (model (carrier C) H))
 (HX:derives G (fact (carrier C) H x a))
 (HB:derives G (Le (unary_mass (Succ (atom tag)) a) (mass_limit C))) :
 derives G (fact (carrier C) H (ArithmeticCheckerProgram.unary tag x) (unary_mass (Succ (atom tag)) a)).
Proof.
 apply unary;[exact HM| |exact HX|exact HB].
 apply tag_fact;[exact HM|];eapply transitive;[apply join_left|exact HB].
Defined.
Definition new_binary G C H tag x y a b (HM:derives G (model (carrier C) H))
 (HX:derives G (fact (carrier C) H x a)) (HY:derives G (fact (carrier C) H y b))
 (HB:derives G (Le (binary_mass (Succ (atom tag)) a b) (mass_limit C))) :
 derives G (fact (carrier C) H (ArithmeticCheckerProgram.binary tag x y) (binary_mass (Succ (atom tag)) a b)).
Proof.
 apply binary;[exact HM| |exact HX|exact HY|exact HB].
 apply tag_fact;[exact HM|];eapply transitive;[apply join_left|exact HB].
Defined.
Definition unary_budget G l w z a x
 (HX:derives G (Le x (ArithmeticReadbackMassBudget.bound l w a))) : derives G
 (Le (unary_mass z x) (ArithmeticReadbackMassBudget.bound l w (unary_mass z a))).
Proof. apply ArithmeticReadbackMassBudget.pair_bound;[apply ArithmeticReadbackMassBudget.input_bound|exact HX]. Defined.
Definition binary_budget G l w z a b x y
 (HX:derives G (Le x (ArithmeticReadbackMassBudget.bound l w a)))
 (HY:derives G (Le y (ArithmeticReadbackMassBudget.bound l w b))) : derives G
 (Le (binary_mass z x y) (ArithmeticReadbackMassBudget.bound l w (binary_mass z a b))).
Proof. apply unary_budget,ArithmeticReadbackMassBudget.pair_bound;assumption. Defined.
End ArithmeticReadbackMassConstructors.
