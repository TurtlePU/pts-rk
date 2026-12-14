(** One field-based capacity for every annotated structural constructor.
    This is a local elementary bound, not a bound for repeated recursion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticNumeralDeductions
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticContextInsertionSyntax ArithmeticHereditaryProgram
 ArithmeticNormalizedProgram ArithmeticTermTowerBounds.
Module ArithmeticJointStructuralBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition shape B:=pair_term (numeral 32) (pair_term B B).
Definition replace_limit B:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [shape B;shape B;shape B;shape B;shape B].
Definition typing_limit B:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing
 [shape B;shape B;shape B;shape B].
Definition capacity B:=Add (replace_limit B) (typing_limit B).
Lemma shape_rename B rho : rename_term rho (shape B)=shape (rename_term rho B).
Proof. unfold shape;rewrite !pair_rename,numeral_rename;reflexivity. Qed.
Lemma shape_subst B sigma : subst_term sigma (shape B)=shape (subst_term sigma B).
Proof. unfold shape;rewrite !pair_subst,numeral_subst;reflexivity. Qed.
Lemma capacity_rename B rho : rename_term rho (capacity B)=capacity (rename_term rho B).
Proof. unfold capacity,replace_limit,typing_limit,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;
 cbn [rename_term];rewrite !invoke_rename;cbn [map];rewrite shape_rename;reflexivity. Qed.
Lemma capacity_subst B sigma : subst_term sigma (capacity B)=capacity (subst_term sigma B).
Proof. unfold capacity,replace_limit,typing_limit,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;
 cbn [subst_term];rewrite !invoke_subst;cbn [map];rewrite shape_subst;reflexivity. Qed.
Definition cover G B : derives G (Le B (shape B)).
Proof. unfold shape;eapply transitive;[apply forget_successor,ArithmeticPairDeductions.left_bound|
 apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition successor G B n (HN:derives G (Le n B)) : derives G (Le (Succ n) (shape B)).
Proof. unfold shape;eapply transitive;[apply successor_monotone;exact HN|].
 eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition unary_bound G B tag a (HA:derives G (Le a B)) : derives G (Le (unary tag a) (shape B)).
Proof. unfold unary,atom,shape;apply pair_monotone.
 - apply ArithmeticNumeralDeductions.order;pose proof (tag_bound tag);lia.
 - eapply transitive;[exact HA|apply forget_successor,ArithmeticPairDeductions.left_bound].
Defined.
Definition binary_bound G B tag a b (HA:derives G (Le a B)) (HB:derives G (Le b B)) :
 derives G (Le (binary tag a b) (shape B)).
Proof. unfold binary,unary,atom,shape;apply pair_monotone.
 - apply ArithmeticNumeralDeductions.order;pose proof (tag_bound tag);lia.
 - apply pair_monotone;assumption.
Defined.
Definition replace_capacity G B : derives G (Le (replace_limit B) (capacity B)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition typing_capacity G B : derives G (Le (typing_limit B) (capacity B)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition shape_capacity G B : derives G (Le (shape B) (capacity B)).
Proof. eapply transitive;[exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
 [shape B;shape B;shape B;shape B;shape B] 0)|apply replace_capacity]. Defined.
Definition replace_head G B r n E t u
 (HR:derives G (Le r (shape B))) (HN:derives G (Le n (shape B)))
 (HE:derives G (Le E (shape B))) (HT:derives G (Le t (shape B)))
 (HU:derives G (Le u (shape B))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;u]) (capacity B)).
Proof. eapply transitive;[|apply replace_capacity].
 unfold replace_limit,ArithmeticHereditaryProgram.query,invoke;apply pair_monotone;[apply reflexive|].
 do 5 (apply pair_monotone;[assumption|]);apply reflexive. Defined.
Definition typing_head G B n D t A
 (HN:derives G (Le n (shape B))) (HD:derives G (Le D (shape B)))
 (HT:derives G (Le t (shape B))) (HA:derives G (Le A (shape B))) :
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;t;A]) (capacity B)).
Proof. eapply transitive;[|apply typing_capacity].
 unfold typing_limit,ArithmeticNormalizedProgram.query,invoke;apply pair_monotone;[apply reflexive|].
 do 4 (apply pair_monotone;[assumption|]);apply reflexive. Defined.
Definition fixed_height:=ArithmeticTermTowerBounds.height (capacity (Var 0)).
Definition tower_bound G B : derives G (Le (capacity B) (ArithmeticTermTowerBounds.iterate fixed_height B)).
Proof. pose proof (ArithmeticTermTowerBounds.expression_bound (capacity (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H.
 rewrite capacity_subst in H;exact H. Defined.
End ArithmeticJointStructuralBounds.
Print Assumptions ArithmeticJointStructuralBounds.replace_head.
Print Assumptions ArithmeticJointStructuralBounds.typing_head.
Print Assumptions ArithmeticJointStructuralBounds.tower_bound.
