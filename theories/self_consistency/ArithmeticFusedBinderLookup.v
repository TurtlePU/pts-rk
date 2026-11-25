(** One retained binder fits in the already chosen compact context model.
    Recover its lookups without nesting the exponential lookup reserve. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticProductComparison ArithmeticNumeralDeductions ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds
 ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticFusedContextRecovery
 ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticOriginalModelExistence ArithmeticContextConstructors
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticFusedLookupRecovery.
Module ArithmeticFusedBinderLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation pair:=pair_term.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation mb:=ArithmeticFusedContextRecovery.capacity.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition swap G a b c:derives G (Eq (Add (Add a b) c) (Add (Add a c) b)).
Proof. eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticAdditionOrder.commutative]|apply symmetry,ArithmeticAdditionAssociativity.associative]. Defined.
Definition pair_margin G x y u v e (gap:derives G (Le (Succ (Add x y)) (Add u v)))
 (left:derives G (Le x u)) (credit:derives G (Le e (Succ (Add x y)))):
 derives G (Le (Add (pair x y) e) (pair u v)).
Proof.
 unfold pair,pair_term.
 eapply left_equality with (s:=Add (Add (numeral 32) (Add (Mul (Add x y) (Add x y)) e)) x).
 - eapply transitivity;[apply addition;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply eq_reflexivity]|apply swap].
 - apply ArithmeticAdditionOrder.monotone;[apply ArithmeticAdditionOrder.right_monotone|exact left].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact credit|].
   eapply left_equality;[apply symmetry;apply arithmetic,addition_successor|apply ArithmeticProductComparison.square_gap;exact gap].
Defined.
Definition padded G c e (small:derives G (Le e (Succ (Add c c)))):
 derives G (Le (Add (pair c c) e) (pair c (pair c Zero))).
Proof. apply pair_margin;[|apply reflexive|exact small].
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticPairDeductions.left_bound.
Defined.
Definition tag_absorb G a x b y (h:derives G (Le (Add x (Succ a)) y)):
 derives G (Le (pair a x) (pair b y)).
Proof. apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.ordered.
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[|exact h]. eapply transitivity;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticSuccessorDeductions.left_successor].
Defined.
Definition extension_data G c X V (base:derives G (Le (numeral 32) c))
 (bx:derives G (Le X c)) (bv:derives G (Le V c)):
 derives G (Le (ext X V) (scope c)).
Proof.
 eapply transitive with (t:=ext c c).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;assumption].
 - apply tag_absorb,padded;eapply transitive;[|apply successor_right,ArithmeticAdditionCancellation.extend_right].
   eapply transitive with (t:=numeral 32);[change (derives G (Le (numeral 28) (numeral 32)));apply ArithmeticNumeralDeductions.order;lia|exact base].
Defined.
Definition context_reserve G c n X V (head:derives G (Le (invoke Context [n;X]) c)) (bv:derives G (Le V c)):
 derives G (Le (invoke Context [Succ n;ext X V]) (mb c)).
Proof.
 assert (base:derives G (Le (numeral 32) c)) by
  (eapply transitive;[apply ArithmeticPairDeductions.tag_bound|exact head]).
 assert (bn:derives G (Le (Succ n) c)).
 { eapply transitive;[|exact head]. eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert (bx:derives G (Le X c)) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [n;X] 1)|exact head]).
 pose proof (extension_data _ _ _ _ base bx bv) as be.
 eapply transitive with (t:=invoke Natural [scope c;scope c]);[|unfold mb,ArithmeticFusedContextRecovery.capacity,ArithmeticScopePolynomialRecovery.capacity;eapply transitive;apply ArithmeticDigitBounds.extend_left].
 eapply transitive with (t:=pair (numeral 3) (pair c (pair (scope c) Zero))).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;
   [exact bn|apply ArithmeticStructuralCallBounds.pair_monotone;[exact be|apply reflexive]]].
 - apply tag_absorb,pair_margin;[| |].
   + eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
     apply ArithmeticAdditionOrder.left_monotone.
     eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   + eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [c;c] 0)|apply reflexive].
   + eapply transitive;[|apply successor_right,ArithmeticAdditionCancellation.extend_right].
     eapply transitive with (t:=numeral 32);[change (derives G (Le (numeral 4) (numeral 32)));apply ArithmeticNumeralDeductions.order;lia|exact base].
Defined.
Definition from_model G P data n X V R (m:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (parent:derives G (ArithmeticFusedLookupRecovery.input P data n X))
 (sc:derives G (ArithmeticCheckerFacts.fact (Q.scope_table P) (Succ (Q.scope_bound P)) Scope [n;V]))
 (bv:derives G (Le V data)) (mr:derives G (ArithmeticCheckerFacts.model (mb data) R (Succ (mb data)))):
 derives G (ArithmeticFusedLookupRecovery.result P (Succ n) (ext X V)).
Proof.
 eapply ArithmeticFusedLookupRecovery.from_compact;[exact m|field parent|exact mr|].
 eapply ArithmeticContextConstructors.extension;[exact mr|exact (ArithmeticFusedLookupRecovery.compact _ _ _ _ _ _ m parent mr)| |].
 - eapply ArithmeticScopePolynomialRecovery.from_fields;
   [exact (ArithmeticTypingOffsetModels.scope_original _ _ m)|exact mr|apply ArithmeticDigitBounds.extend_left|exact sc| |exact bv].
   eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [n;X] 0)|field parent].
 - apply context_reserve;[field parent|exact bv].
Defined.
Definition extension G P data n X V (m:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (parent:derives G (ArithmeticFusedLookupRecovery.input P data n X))
 (sc:derives G (ArithmeticCheckerFacts.fact (Q.scope_table P) (Succ (Q.scope_bound P)) Scope [n;V]))
 (bv:derives G (Le V data)):
 derives G (ArithmeticFusedLookupRecovery.result P (Succ n) (ext X V)).
Proof.
 pose proof (renaming _ _ S m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (renaming _ _ S parent) as pp;rewrite ArithmeticFusedLookupRecovery.input_ren in pp.
 pose proof (renaming _ _ S sc) as ss;rewrite ArithmeticCheckerFacts.fact_rename in ss.
 pose proof (renaming _ _ S bv) as bb.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (mb data) (Succ (mb data)))|].
 unfold shift_formula;rewrite ArithmeticFusedLookupRecovery.result_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply from_model;[apply under;exact mm|apply under;exact pp|apply under;exact ss|apply under;exact bb|].
 match goal with |-derives (?w::?J) _=>pose proof (and_right _ _ _ (here J w)) as mr;
 unfold shift_term in mr;cbn [rename_term] in mr;rewrite ArithmeticFusedContextRecovery.capacity_rename in mr;exact mr end.
Defined.
Definition head_increases G n X V:derives G (Le (Succ (invoke Context [n;X])) (invoke Context [Succ n;ext X V])).
Proof.
 apply ArithmeticPairDeductions.ordered.
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticPairDeductions.ordered.
 eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound
 |apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition no_same_head G n X V (h:derives G (Le (invoke Context [Succ n;ext X V]) (invoke Context [n;X]))):
 derives G Bot.
Proof. eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply transitive;[apply head_increases|exact h]]. Defined.
End ArithmeticFusedBinderLookup.
Print Assumptions ArithmeticFusedBinderLookup.context_reserve.
Print Assumptions ArithmeticFusedBinderLookup.extension.
Print Assumptions ArithmeticFusedBinderLookup.no_same_head.
