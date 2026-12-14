(** The nine structural replacement constructors. Every local bound follows from the literal head or an actual recursive certificate; all original guards remain explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPairDeductions ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRawReplacementProgram ArithmeticRawReplacementConstruction.
Module ArithmeticRawReplacementConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticRawReplacementConstruction.ArithmeticRawReplacementConstruction.
Definition head_field G W op xs j (H:derives G (Le (query op xs) W)) :
  derives G (Le (nth j xs Zero) W).
Proof. eapply transitive;[apply call_field|exact H]. Defined.
Definition recursive_field G W T op xs j (H:derives G (fact T (Succ W) op xs)) :
  derives G (Le (nth j xs Zero) W).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot op) xs j H). Defined.

Definition get_zero G W R d T E u (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Get [binary GExtend (E) (u);Zero;u]) W)) : derives G (fact T (Succ W) Get [binary GExtend (E) (u);Zero;u]).
Proof.
  eapply (instance G (get_zero) 0 W R d T (fun z=>match z with 0=>E|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|z]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Get [binary GExtend (E) (u);Zero;u] 0 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Get [binary GExtend (E) (u);Zero;u] 0 HW)].
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition get_successor G W R d T E u i v (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Get [E;i;v]))
  (HW:derives G (Le (query Get [binary GExtend (E) (u);Succ (i);v]) W)) : derives G (fact T (Succ W) Get [binary GExtend (E) (u);Succ (i);v]).
Proof.
  eapply (instance G (get_successor) 1 W R d T (fun z=>match z with 0=>E|1=>u|2=>i|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Get [binary GExtend (E) (u);Succ (i);v] 0 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Get [binary GExtend (E) (u);Succ (i);v] 0 HW)].
    + eapply transitive;[apply successor_right,reflexive|exact (head_field G W Get [binary GExtend (E) (u);Succ (i);v] 1 HW)].
    + exact (head_field G W Get [binary GExtend (E) (u);Succ (i);v] 2 HW).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Get [E;i;v]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition shift_empty G W R d T  (HM:derives G (model W R d T (Succ W)))
  (HW:derives G (Le (query Map [atom GEmpty;atom GEmpty]) W)) : derives G (fact T (Succ W) Map [atom GEmpty;atom GEmpty]).
Proof.
  eapply (instance G (shift_empty) 2 W R d T (fun _=>Zero));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros z Hz;cbn in Hz;exfalso;lia.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition shift_extension G W R d T E u F v (HM:derives G (model W R d T (Succ W)))
  (HP0:derives G (fact T (Succ W) Map [E;F]))
  (HX0:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;u;v]))
  (HW:derives G (Le (query Map [binary GExtend (E) (u);binary GExtend (F) (v)]) W)) : derives G (fact T (Succ W) Map [binary GExtend (E) (u);binary GExtend (F) (v)]).
Proof.
  eapply (instance G (shift_extension) 3 W R d T (fun z=>match z with 0=>E|1=>u|2=>F|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Map [binary GExtend (E) (u);binary GExtend (F) (v)] 0 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Map [binary GExtend (E) (u);binary GExtend (F) (v)] 0 HW)].
    + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Map [binary GExtend (E) (u);binary GExtend (F) (v)] 1 HW)].
    + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Map [binary GExtend (E) (u);binary GExtend (F) (v)] 1 HW)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Map [E;F]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HP0|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Shift [Zero;u;v]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HX0|].
    apply eq_reflexivity.
Defined.

Definition replace_sort G W R d T n E x (HM:derives G (model W R d T (Succ W)))
 (HX0:derives G (ArithmeticCheckerFacts.fact R d Scope [n;unary TSort x]))
 (HW:derives G (Le (query Replace [n;E;unary TSort x;unary TSort x]) W)) : derives G (fact T (Succ W) Replace [n;E;unary TSort x;unary TSort x]).
Proof.
 eapply (instance G (sort_rule) 4 W R d T (fun z=>match z with 0=>n|1=>E|_=>x end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
 - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (head_field G W Replace [n;E;unary TSort x;unary TSort x] 0 HW).
   + exact (head_field G W Replace [n;E;unary TSort x;unary TSort x] 1 HW).
   + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (head_field G W Replace [n;E;unary TSort x;unary TSort x] 2 HW)].
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - change (derives G (And (inst (invoke Scope [n;unary TSort x]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
   apply and_intro;[exact HX0|].
   apply eq_reflexivity.
Defined.
Definition replace_variable G W R d T n E x i v (HM:derives G (model W R d T (Succ W)))
 (HP0:derives G (fact T (Succ W) Get [E;i;v]))
 (HX0:derives G (ArithmeticCheckerFacts.fact R d Natural [x;i]))
 (HW:derives G (Le (query Replace [n;E;unary TVar x;v]) W)) : derives G (fact T (Succ W) Replace [n;E;unary TVar x;v]).
Proof.
 eapply (instance G (variable_rule) 5 W R d T (fun z=>match z with 0=>n|1=>E|2=>x|3=>i|_=>v end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
 - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (head_field G W Replace [n;E;unary TVar x;v] 0 HW).
   + exact (head_field G W Replace [n;E;unary TVar x;v] 1 HW).
   + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (head_field G W Replace [n;E;unary TVar x;v] 2 HW)].
   + exact (recursive_field G W T Get [E;i;v] 1 HP0).
   + exact (head_field G W Replace [n;E;unary TVar x;v] 3 HW).
 - apply eq_reflexivity.
 - change (derives G (And (inst (query Get [E;i;v]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
   apply and_intro;[exact HP0|].
   apply eq_reflexivity.
 - change (derives G (And (inst (invoke Natural [x;i]) (predicate R d)) (Eq Zero Zero)));rewrite !predicate_inst.
   apply and_intro;[exact HX0|].
   apply eq_reflexivity.
Defined.
Definition replace_product G W R d T n E a b x y F (HM:derives G (model W R d T (Succ W)))
 (HP0:derives G (fact T (Succ W) Replace [n;E;a;x]))
 (HP1:derives G (fact T (Succ W) Map [E;F]))
 (HP2:derives G (fact T (Succ W) Replace [Succ n;binary GExtend F (unary TVar (nc 0));b;y]))
 (HW:derives G (Le (query Replace [n;E;binary TPi a b;binary TPi x y]) W)) : derives G (fact T (Succ W) Replace [n;E;binary TPi a b;binary TPi x y]).
Proof.
 eapply (instance G (binder_rule false) 6 W R d T (fun z=>match z with 0=>n|1=>E|2=>a|3=>b|4=>x|5=>y|_=>F end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
 - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (head_field G W Replace [n;E;binary TPi a b;binary TPi x y] 0 HW).
   + exact (head_field G W Replace [n;E;binary TPi a b;binary TPi x y] 1 HW).
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [n;E;binary TPi a b;binary TPi x y] 2 HW)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [n;E;binary TPi a b;binary TPi x y] 2 HW)].
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [n;E;binary TPi a b;binary TPi x y] 3 HW)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [n;E;binary TPi a b;binary TPi x y] 3 HW)].
   + exact (recursive_field G W T Map [E;F] 1 HP1).
 - apply eq_reflexivity.
 - change (derives G (And (inst (query Replace [n;E;a;x]) (predicate T (Succ W))) (And (inst (query Map [E;F]) (predicate T (Succ W))) (And (inst (query Replace [Succ n;binary GExtend F (unary TVar (nc 0));b;y]) (predicate T (Succ W))) (Eq Zero Zero)))));rewrite !predicate_inst.
   apply and_intro;[exact HP0|].
   apply and_intro;[exact HP1|].
   apply and_intro;[exact HP2|].
   apply eq_reflexivity.
 - apply eq_reflexivity.
Defined.
Definition replace_lambda G W R d T n E a b x y F (HM:derives G (model W R d T (Succ W)))
 (HP0:derives G (fact T (Succ W) Replace [n;E;a;x]))
 (HP1:derives G (fact T (Succ W) Map [E;F]))
 (HP2:derives G (fact T (Succ W) Replace [Succ n;binary GExtend F (unary TVar (nc 0));b;y]))
 (HW:derives G (Le (query Replace [n;E;binary TLam a b;binary TLam x y]) W)) : derives G (fact T (Succ W) Replace [n;E;binary TLam a b;binary TLam x y]).
Proof.
 eapply (instance G (binder_rule true) 7 W R d T (fun z=>match z with 0=>n|1=>E|2=>a|3=>b|4=>x|5=>y|_=>F end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
 - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (head_field G W Replace [n;E;binary TLam a b;binary TLam x y] 0 HW).
   + exact (head_field G W Replace [n;E;binary TLam a b;binary TLam x y] 1 HW).
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [n;E;binary TLam a b;binary TLam x y] 2 HW)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [n;E;binary TLam a b;binary TLam x y] 2 HW)].
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [n;E;binary TLam a b;binary TLam x y] 3 HW)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [n;E;binary TLam a b;binary TLam x y] 3 HW)].
   + exact (recursive_field G W T Map [E;F] 1 HP1).
 - apply eq_reflexivity.
 - change (derives G (And (inst (query Replace [n;E;a;x]) (predicate T (Succ W))) (And (inst (query Map [E;F]) (predicate T (Succ W))) (And (inst (query Replace [Succ n;binary GExtend F (unary TVar (nc 0));b;y]) (predicate T (Succ W))) (Eq Zero Zero)))));rewrite !predicate_inst.
   apply and_intro;[exact HP0|].
   apply and_intro;[exact HP1|].
   apply and_intro;[exact HP2|].
   apply eq_reflexivity.
 - apply eq_reflexivity.
Defined.
Definition replace_application G W R d T n E f u x y (HM:derives G (model W R d T (Succ W)))
 (HP0:derives G (fact T (Succ W) Replace [n;E;f;x]))
 (HP1:derives G (fact T (Succ W) Replace [n;E;u;y]))
 (HW:derives G (Le (query Replace [n;E;binary TApp f u;binary TApp x y]) W)) : derives G (fact T (Succ W) Replace [n;E;binary TApp f u;binary TApp x y]).
Proof.
 eapply (instance G (application_rule) 8 W R d T (fun z=>match z with 0=>n|1=>E|2=>f|3=>u|4=>x|_=>y end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
 - intros [|[|[|[|[|[|z]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (head_field G W Replace [n;E;binary TApp f u;binary TApp x y] 0 HW).
   + exact (head_field G W Replace [n;E;binary TApp f u;binary TApp x y] 1 HW).
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [n;E;binary TApp f u;binary TApp x y] 2 HW)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [n;E;binary TApp f u;binary TApp x y] 2 HW)].
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W Replace [n;E;binary TApp f u;binary TApp x y] 3 HW)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W Replace [n;E;binary TApp f u;binary TApp x y] 3 HW)].
 - apply eq_reflexivity.
 - change (derives G (And (inst (query Replace [n;E;f;x]) (predicate T (Succ W))) (And (inst (query Replace [n;E;u;y]) (predicate T (Succ W))) (Eq Zero Zero))));rewrite !predicate_inst.
   apply and_intro;[exact HP0|].
   apply and_intro;[exact HP1|].
   apply eq_reflexivity.
 - apply eq_reflexivity.
Defined.

End ArithmeticRawReplacementConstructors.
