(** Every Binary fact in the original checker has a length at least six,
    and its actual input integer carries the leading binary sentinel 2^l.
    The equations of the original pair and atom clauses are used verbatim. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticMultiplicationOrder ArithmeticExponentLaws ArithmeticNumeralExponent
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTreeCodes ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseInvariant
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerRules
 ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryLengthSyntax.
Module ArithmeticBinaryLength.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryLengthSyntax.ArithmeticBinaryLengthSyntax.

Local Definition cancel_sum G a b c (H:derives G (Le (Add a c) (Add b c))) : derives G (Le a b).
Proof.
 eapply or_elim;[apply compare|apply here|apply false_elim].
 eapply imp_elim;[apply successor_impossible|].
 eapply ArithmeticOrderDeductions.transitive;[|apply under;exact H].
 eapply left_equality;[apply left_successor|].
 apply ArithmeticAdditionOrder.monotone;[apply here|apply reflexive].
Defined.
Definition pair_bound G p a u b v
 (HA:derives G (Le (Exp a) u)) (HB:derives G (Le (Exp b) v))
 (E:derives G (Eq (Add p (Exp (Succ a))) (Add (Succ (Add u u)) (Mul (Exp (Succ a)) v)))) :
 derives G (Le (Exp (Succ (Add a b))) p).
Proof.
 eapply left_equality;[apply exponential,left_successor|].
 eapply left_equality;[apply symmetry,ArithmeticExponentLaws.sum|].
 eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticMultiplicationOrder.right_monotone;exact HB|].
 eapply (cancel_sum _ _ _ (Exp (Succ a)));eapply right_equality;[apply symmetry;exact E|].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.monotone;[|apply reflexive].
 eapply left_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 apply successor_right,ArithmeticAdditionOrder.monotone;exact HA.
Defined.
Lemma atom_size tag : local_count (binary_atom tag)=0.
Proof. destruct tag;reflexivity. Qed.
Local Definition atom_step G tag B R t p l :
 branch (binary_atom tag) G B R (Succ B) (invoke Binary [t;p;l]) (bounds p l).
Proof.
 unfold branch;rewrite atom_size,raise_zero.
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_atom tag) R (Succ B) Binary
 [atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6] [t;p;l] 1 eq_refl (here _ _)) as EP;
 pose proof (argument C (binary_atom tag) R (Succ B) Binary
 [atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6] [t;p;l] 2 eq_refl (here _ _)) as EL end.
 rewrite atom_size in EP,EL;cbn [nth] in EP,EL;unfold up in EP,EL;rewrite term_identity in EP,EL.
 apply and_intro;[eapply right_equality;[exact EL|apply reflexive]|].
 eapply left_equality;[apply exponential;exact EL|];eapply right_equality;[exact EP|].
 eapply left_equality;[apply symmetry,ArithmeticNumeralExponent.power|apply extend_right].
Defined.
Local Definition atom_branches G tags B R t p l :
 branches (map binary_atom tags) G B R (Succ B) (invoke Binary [t;p;l]) (bounds p l).
Proof. induction tags;[exact tt|split;[apply atom_step|exact IHtags]]. Defined.
Local Definition pair_step G B R t p l (HP:derives G (before (property B R) t)) :
 branch binary_pair G B R (Succ B) (invoke Binary [t;p;l]) (bounds p l).
Proof.
 pose proof (push 7 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;change (derives (matrix binary_pair R (Succ B) (invoke Binary [t;p;l])::context 7 B G)
 (bounds (up 7 p) (up 7 l))).
 match goal with |-derives ?C _=>
 pose proof (argument C binary_pair R (Succ B) Binary [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]
   [t;p;l] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C binary_pair R (Succ B) Binary [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]
   [t;p;l] 1 eq_refl (here _ _)) as EP;
 pose proof (argument C binary_pair R (Succ B) Binary [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]
   [t;p;l] 2 eq_refl (here _ _)) as EL;
 pose proof (premise C binary_pair R (Succ B) (invoke Binary [t;p;l]) 0 Binary [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (premise C binary_pair R (Succ B) (invoke Binary [t;p;l]) 1 Binary [Var 1;Var 5;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as FB;
 pose proof (tests C binary_pair R (Succ B) (invoke Binary [t;p;l]) (here _ _)) as Gd;
 assert (SA:derives C (Le (Succ (Var 0)) (up 7 t))) by (eapply right_equality;[exact ET|apply left_bound]);
 assert (SB:derives C (Le (Succ (Var 1)) (up 7 t))) by (eapply right_equality;[exact ET|apply right_bound]);
 pose proof (use_row _ _ _ _ (under _ _ _ PP) SA) as IA;pose proof (use_row _ _ _ _ (under _ _ _ PP) SB) as IB end.
 rewrite instantiate in IA,IB.
 pose proof (use_at _ _ _ _ _ _ IA FA) as HA;pose proof (use_at _ _ _ _ _ _ IB FB) as HB.
 apply and_intro;[eapply right_equality;[exact EL|apply successor_right;eapply ArithmeticOrderDeductions.transitive;
 [eapply and_left;exact HA|apply extend_right]]|].
 eapply right_equality;[exact EP|];eapply left_equality;[apply exponential;exact EL|].
 eapply pair_bound;[eapply and_right;exact HA|eapply and_right;exact HB|eapply and_left;exact Gd].
Defined.
Definition all_bounds G B R (M:derives G (model B R (Succ B))) : derives G (All (property B R)).
Proof.
 apply course_of_values;[apply bounded_property|].
 pose proof (renaming _ _ S M) as MR;rewrite model_rename in MR.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>assert (HP:derives C (before (property (shift_term B) (shift_term R)) (Var 0))) by
 (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R));apply here);
 pose proof (push 2 (shift_term B) C _ (under _ _ _ MR)) as MS;unfold raise in MS;rewrite model_rename in MS;
 pose proof (push 2 (shift_term B) C _ HP) as PH;unfold raise in PH;rewrite before_rename,property_rename in PH end.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply checker;[|apply under;exact MS|eapply and_left;apply here|eapply and_right;apply here].
 split;[apply pair_step;apply under;exact PH|apply atom_branches].
Defined.
Definition binary_lower G B R t p l (M:derives G (model B R (Succ B))) (F:derives G (fact R (Succ B) Binary [t;p;l])) :
 derives G (bounds p l).
Proof. pose proof (all_elim G _ t (all_bounds G B R M)) as A;rewrite instantiate in A;exact (use_at G B R t p l A F). Defined.
End ArithmeticBinaryLength.
Print Assumptions ArithmeticBinaryLength.pair_bound.
Print Assumptions ArithmeticBinaryLength.binary_lower.
