(** Actual finite standard-reduction constructors. Head paths and recursive
    reductions are premises, not presumed total computations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticPairDeductions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticHornProofs
 ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticStandardConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticStandardProgram.ArithmeticStandardProgram.

Definition leaf_intro G V H m S (variable:bool) idx n t h a
 (E:nth_error program idx=Some (leaf (if variable then TVar else TSort)))
 (MS:derives G (model V H m S))
 (HP:derives G (ArithmeticCheckerFacts.fact H m Context [n;t;h;unary (if variable then TVar else TSort) a]))
 (HB:derives G (Le (query n t h (unary (if variable then TVar else TSort) a)) V)) :
 derives G (fact V S n t h (unary (if variable then TVar else TSort) a)).
Proof.
 destruct variable.
 all:eapply (ArithmeticRelativeHornConstruction.instance G program _ idx V H m S (Succ V)
 (fun z=>match z with 0=>n|1=>t|2=>h|_=>a end) _);
 [exact E|exact MS| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |apply successor_monotone;exact HB].
 all:try solve [change (derives G (And (inst (query n t h (unary TVar a)) (predicate H m)) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity]].
 all:try solve [change (derives G (And (inst (query n t h (unary TSort a)) (predicate H m)) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity]].
 all:intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
 all:match type of HB with derives ?Ctx (Le (query ?nn ?tt ?hh ?out) ?lim)=>
 first [eapply transitive;[exact (call_field G Context [n;t;h;out] 0)|exact HB]
 |eapply transitive;[exact (call_field G Context [n;t;h;out] 1)|exact HB]
 |eapply transitive;[exact (call_field G Context [n;t;h;out] 2)|exact HB]
 |eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|];eapply transitive;[exact (call_field G Context [n;t;h;out] 3)|exact HB]] end.
Defined.

Definition sort G V H m S n t h a
 (MS:derives G (model V H m S))
 (HP:derives G (ArithmeticCheckerFacts.fact H m Context [n;t;h;unary TSort a]))
 (HB:derives G (Le (query n t h (unary TSort a)) V)) :
 derives G (fact V S n t h (unary TSort a)):=leaf_intro G V H m S false 0 n t h a eq_refl MS HP HB.
Definition variable G V H m S n t h a
 (MS:derives G (model V H m S))
 (HP:derives G (ArithmeticCheckerFacts.fact H m Context [n;t;h;unary TVar a]))
 (HB:derives G (Le (query n t h (unary TVar a)) V)) :
 derives G (fact V S n t h (unary TVar a)):=leaf_intro G V H m S true 1 n t h a eq_refl MS HP HB.

Definition binary_intro G V H m S q idx n t h i j a b c d
 (E:nth_error program idx=Some (binary_rule (tag q) (match q with AppNode=>false|_=>true end)))
 (MS:derives G (model V H m S))
 (HA:derives G (fact V S n a i c))
 (HD:derives G (fact V S (next q n) b j d))
 (HP:derives G (ArithmeticCheckerFacts.fact H m Context [n;t;h;binary (tag q) a b]))
 (HB:derives G (Le (query n t (Add h (Add i j)) (binary (tag q) c d)) V)) :
 derives G (fact V S n t (Add h (Add i j)) (binary (tag q) c d)).
Proof.
 destruct q.
 all:eapply (ArithmeticRelativeHornConstruction.instance G program _ idx V H m S (Succ V)
 (fun z=>match z with 0=>n|1=>t|2=>h|3=>i|4=>j|5=>a|6=>b|7=>c|_=>d end)
 _);
 [exact E|exact MS| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact HB].
 all:try solve [match type of HP with derives ?Ctx (ArithmeticCheckerFacts.fact ?ext ?width Context ?xs)=>change (derives G (And (inst (invoke Context xs) (predicate H m)) (Eq Zero Zero))) end;rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity]].
 all:try solve [change (derives G (And (inst (query n a i c) (predicate S (Succ V)))
 (And (inst (query (Succ n) b j d) (predicate S (Succ V))) (Eq Zero Zero))));
 rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[exact HD|apply eq_reflexivity]]].
 all:try solve [change (derives G (And (inst (query n a i c) (predicate S (Succ V)))
 (And (inst (query n b j d) (predicate S (Succ V))) (Eq Zero Zero))));
 rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[exact HD|apply eq_reflexivity]]].
 all:intros [|[|[|[|[|[|[|[|[|z]]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
 all:try solve [match type of HB with derives ?Ctx (Le (query ?nn ?tt (Add ?hh (Add ?ii ?jj)) ?out) ?lim)=>eapply transitive;[exact (call_field G Context [n;t;Add h (Add i j);out] 0)|exact HB] end].
 all:try solve [match type of HB with derives ?Ctx (Le (query ?nn ?tt (Add ?hh (Add ?ii ?jj)) ?out) ?lim)=>eapply transitive;[exact (call_field G Context [n;t;Add h (Add i j);out] 1)|exact HB] end].
 all:try solve [match type of HB with derives ?Ctx (Le (query ?nn ?tt (Add ?hh (Add ?ii ?jj)) ?out) ?lim)=>eapply transitive;[apply extend_right|];eapply transitive;[exact (call_field G Context [n;t;Add h (Add i j);out] 2)|exact HB] end].
 all:apply reflects;first
 [exact (field_bound G S (Succ V) Context [n;a;i;c] 1 HA)
 |exact (field_bound G S (Succ V) Context [n;a;i;c] 2 HA)
 |exact (field_bound G S (Succ V) Context [n;a;i;c] 3 HA)
 |exact (field_bound G S (Succ V) Context [Succ n;b;j;d] 1 HD)
 |exact (field_bound G S (Succ V) Context [Succ n;b;j;d] 2 HD)
 |exact (field_bound G S (Succ V) Context [Succ n;b;j;d] 3 HD)
 |exact (field_bound G S (Succ V) Context [n;b;j;d] 1 HD)
 |exact (field_bound G S (Succ V) Context [n;b;j;d] 2 HD)
 |exact (field_bound G S (Succ V) Context [n;b;j;d] 3 HD)].
Defined.
End ArithmeticStandardConstructors.
Print Assumptions ArithmeticStandardConstructors.sort.
Print Assumptions ArithmeticStandardConstructors.variable.
Print Assumptions ArithmeticStandardConstructors.binary_intro.
