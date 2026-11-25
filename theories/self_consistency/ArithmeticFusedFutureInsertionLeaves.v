(** Original low typings, universes and current variable lookups in every kept-binder world. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticOffsetShiftCases ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetReadbackConstructors
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticTypingOffset ArithmeticAuxiliaryTypingConstructors ArithmeticOffsetContextInvariant ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup ArithmeticIndexOffset ArithmeticIndexOffsetBinder ArithmeticModelCarrier ArithmeticOffsetSubstitutionCarrier ArithmeticAdditionOrder ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftIndexSyntax ArithmeticTreeCodes.
Module ArithmeticFusedFutureInsertionLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation tr:=rename_term.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation w:=ArithmeticFusedFutureInsertions.world.
Local Abbreviation f:=ArithmeticFusedFutureInsertions.all.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation req:=ArithmeticFusedFutureInsertions.possible.
Local Abbreviation ext x a:=(binary GExtend x a).
Local Abbreviation sort a:=(unary TSort a).
Local Abbreviation ctx P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Local Abbreviation grd P g i:=(fact (src_original P) (Succ (src_bound P)) Natural [g;i]).
Local Abbreviation nf P n A:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation read P n A c:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;A;c;A]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Abbreviation low P n D t A:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;t;A]).
Local Abbreviation zero:=(ArithmeticCheckerProgram.nc 0).
Definition original_at G P n D t A d I k E u B (hp:derives G (valid P)) (lo:derives G (low P n D t A))
 (call:derives G (req P n D t A d I k E u B)):derives G (ty (out P) (Add n d) E u B).
Proof. pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I).
 exact (and_right _ _ _ (ArithmeticTypingOffset.typing_transport G Q n D t A k E u B
 (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp (and_left _ _ _ call))
 lo ltac:(field (and_left _ _ _ call)) ltac:(field call) ltac:(field call))).
Defined.
Definition original G P n D t A (hp:derives G (valid P)) (lo:derives G (low P n D t A)):derives G (f P n D t A).
Proof. pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ hp) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ lo) as q;unfold raise in q;rewrite fact_rename in q.
 apply introduce,imp_intro;eapply (original_at _ (up_parameters 6 P));[apply under;exact m|apply under;exact q|apply here]. Defined.
Definition sort_at G P n D a v d I k E u B (hp:derives G (valid P)) (sc:derives G (ctx P n D))
 (ga:derives G (grd P a v)) (call:derives G (req P n D (sort a) (sort zero) d I k E u B)):derives G (ty (out P) (Add n d) E u B).
Proof. pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I);pose proof (and_left _ _ _ call) as world.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetOperations.offset_model _ Q hq) as M.
 pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k d a u M ltac:(field call)) as eu.
 pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k d zero B M ltac:(field call)) as eb.
 pose proof (ArithmeticTypingOffsetHeads.typing_head _ Q n D k E (sort a) (sort zero) u B hq ltac:(field world) sc ltac:(field call) ltac:(field call)) as size.
 eapply ArithmeticTypingOffsetLeaves.values_transport;[exact eu|exact eb|eapply ArithmeticAuxiliaryTypingConstructors.sort];
 [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q hq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q hq)|field world|
 exact (ArithmeticTypingOffsetModels.old_fact _ Q Natural [a;v] hq ga)|exact (ArithmeticTypingOffsetResults.bound _ Q _ _ u B _ _ eu eb size)].
Defined.
Definition universe G P n D a v (hp:derives G (valid P)) (sc:derives G (ctx P n D)) (ga:derives G (grd P a v)):derives G (f P n D (sort a) (sort zero)).
Proof. pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ hp) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ sc) as c;unfold raise in c;rewrite fact_rename in c.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ ga) as q;unfold raise in q;rewrite fact_rename in q.
 apply introduce,imp_intro;eapply (sort_at _ (up_parameters 6 P));[apply under;exact m|apply under;exact c|apply under;exact q|apply here]. Defined.
Definition variable_args P n D a i A:=And (ctx P n D) (And (fact (scope_table P) (Succ (scope_bound P)) Natural [a;i])
 (And (fact (scope_table P) (Succ (scope_bound P)) Lookup [D;i;A]) (Le (Succ i) n))).
Lemma var_ren P n D a i A r:rename_formula r (variable_args P n D a i A)=variable_args (rename_parameters r P) (tr r n) (tr r D) (tr r a) (tr r i) (tr r A).
Proof. unfold variable_args;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition var_values G P n D a i A d I k E u B b j (hp:derives G (valid P)) (ar:derives G (variable_args P n D a i A))
 (call:derives G (req P n D (unary TVar a) A d I k E u B))
 (val:derives G (Eq u (unary TVar b)))
 (num:derives G (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P)) Natural [b;j]))
 (map:derives G (ArithmeticIndexOffset.offset k d i j)):derives G (ty (out P) (Add n d) E u B).
Proof. pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I);pose proof (and_left _ _ _ call) as world.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 pose proof (ArithmeticTypingOffsetHeads.typing_head _ Q n D k E (unary TVar a) A u B hq ltac:(field world) ltac:(field ar) ltac:(field call) ltac:(field call)) as size.
 pose proof (ArithmeticOffsetContextInvariant.valid G (contexts Q) I n D k E (ArithmeticTypingOffsetSetup.insertion_model G Q hq) (ArithmeticTypingOffsetSetup.context_conditions G Q hq) ltac:(field world)) as env.
 eapply (ArithmeticTypingOffsetLeaves.values_transport _ _ _ _ _ _ _ (unary TVar b) B);[exact val|apply eq_reflexivity|].
 eapply (ArithmeticAuxiliaryTypingConstructors.variable G (out_bound Q) (out_aux_bound Q) (out_original Q) (out_aux Q) (Add n d) E b j B);
 [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q hq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q hq)|field world|
 exact (ArithmeticTypingOffsetOperations.offset_syntax_fact _ Q Natural [b;j] hq num)|
 eapply (ArithmeticOffsetLookupSyntax.use_map _ (substitutions Q) (scope_bound Q) (scope_table Q) (out_bound Q) (out_original Q) D E k d i A j B);[field env|exact (ArithmeticTypingOffsetModels.amount_input_bound _ Q hq)|field ar|exact map|field call]|
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticIndexOffsetBinder.output_bound _ _ _ _ _ map)|eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.monotone;[field ar|apply reflexive]]]|
 exact (ArithmeticTypingOffsetResults.bound _ Q _ _ u B _ B val (eq_reflexivity _ _) size)].
Defined.
Definition var_at G P n D a i A d I k E u B (hp:derives G (valid P)) (ar:derives G (variable_args P n D a i A))
 (call:derives G (req P n D (unary TVar a) A d I k E u B)):derives G (ty (out P) (Add n d) E u B).
Proof. pose (Q:=ArithmeticTypingOffsetReamount.at_amount P d I);pose proof (and_left _ _ _ call) as world.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp world) as hq.
 assert (nu:derives G (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P)) Natural [a;i])).
 { eapply ArithmeticModelCarrier.original_fact;[|exact (ArithmeticTypingOffsetModels.scope_original _ P hp)|exact (ArithmeticTypingOffsetOperations.offset_original _ Q hq)|field ar].
   eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_input_bound _ P hp)|exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ Q hq))]. }
 pose proof (ArithmeticOffsetShiftIndexView.variable_view G _ _ _ k d a i u (ArithmeticTypingOffsetOperations.offset_original _ Q hq) (ArithmeticTypingOffsetOperations.offset_model _ Q hq) nu ltac:(field call)) as v.
 pose proof (push 2 (offset_bound P) G _ hp) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 2 (offset_bound P) G _ ar) as r;unfold raise in r;rewrite var_ren in r.
 pose proof (push 2 (offset_bound P) G _ call) as q;unfold raise in q;rewrite ArithmeticFusedFutureInsertions.possible_ren,ArithmeticArgumentPruning.unary_rename in q.
 unfold ArithmeticOffsetShiftIndexSyntax.result in v;eapply eliminate;[|exact v]. unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 match goal with |-derives (?hh::?gg) _=>pose proof (here gg hh) as view end.
 eapply (var_values _ (up_parameters 2 P) (up 2 n) (up 2 D) (up 2 a) (up 2 i) (up 2 A) (up 2 d) (up 2 I) (up 2 k) (up 2 E) (up 2 u) (up 2 B) (Var 1) (Var 0));[apply under;exact m|apply under;exact r|apply under;exact q|field view|field view|field view].
Defined.
Definition variable G P n D a i A (hp:derives G (valid P)) (ar:derives G (variable_args P n D a i A)):derives G (f P n D (unary TVar a) A).
Proof. pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ hp) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box P) G _ ar) as q;unfold raise in q;rewrite var_ren in q.
 apply introduce,imp_intro;eapply (var_at _ (up_parameters 6 P));[apply under;exact m|apply under;exact q|apply here]. Defined.
End ArithmeticFusedFutureInsertionLeaves.
Print Assumptions ArithmeticFusedFutureInsertionLeaves.original.
Print Assumptions ArithmeticFusedFutureInsertionLeaves.universe.
Print Assumptions ArithmeticFusedFutureInsertionLeaves.variable.
