(** Graded observation of the same computed leaf witnesses in a physical frame. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCallArguments ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes ArithmeticNumericEnvelopes
 ArithmeticNaturalHeadRecovery ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTypingOffsetOperations
 ArithmeticFusedLookupRecovery ArithmeticPrefixVariableSyntax ArithmeticFusedScopedVariable ArithmeticFusedScopedVariablePaths ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureEntry ArithmeticFusedFutureWorldEnvironment
 ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureFamilyLeaves ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFuturePhysicalChild ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureLeaves ArithmeticFusedPathSort ArithmeticFusedInsertionPaths
 ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths ArithmeticFusedGradedResult ArithmeticFusedFutureGuardedWorld
 ArithmeticDomainDeductions ArithmeticAdditionOrder ArithmeticBoundedBlockMapping.
Module ArithmeticFusedGradedLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Raw:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Module Scoped:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module Gr:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module Result:=ArithmeticFusedGradedResult.ArithmeticFusedGradedResult.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation joined:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation sort a:=(unary TSort a).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].

Definition scoped_closed G P U (c:derives G (Raw.closed P U)):derives G (Scoped.closed P U).
Proof.
 pose proof (push 11 (Raw.box P) G _ c) as lifted;unfold raise in lifted;rewrite Raw.closed_ren in lifted.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (Raw.apply_rule _ (W.up0 11 P) (up 11 U) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)
   (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under;exact lifted|apply under,under,here|eapply and_left;apply under,here|apply here].
Defined.
Definition forget_lookup G P x y (p:derives G (Scoped.path P x y)):derives G (Raw.path P x y).
Proof.
 apply and_intro;[exact (and_left _ _ _ p)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ p))|]].
 pose proof (push 1 (Raw.choices P) G _ (and_right _ _ _ (and_right _ _ _ p))) as L.
 unfold raise in L;rewrite Scoped.link_ren in L.
 apply introduce,imp_intro,imp_intro.
 eapply Scoped.use_link;[apply under,under;exact L|apply under,under,here|apply scoped_closed,under,here|apply here].
Defined.
Local Abbreviation grade P a i:=(fact (Q.src_original (W.core P)) (Succ (Q.src_bound (W.core P))) Natural [a;i]).
Definition sort_terminal G P a i n D t A
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P))) (gr:derives G (grade P a i))
 (v:derives G (ArithmeticFusedPathSort.value P a n D t A)):derives G (W.all P n D t A).
Proof.
 pose (b:=ArithmeticFusedFutureInsertions.box (W.core P)).
 pose proof (push 6 b G _ m) as h;unfold raise in h;rewrite ArithmeticTypingOffsetSetup.conditions_rename in h.
 pose proof (push 6 b G _ gr) as z;unfold raise in z;rewrite fact_rename in z.
 pose proof (push 6 b G _ v) as old;unfold raise in old;rewrite ArithmeticFusedPathSort.value_ren in old.
 apply introduce,imp_intro.
 match goal with |-derives ?J _=>pose proof (ArithmeticFusedPathSort.after J (W.up0 6 P) (up 6 a) (up 6 i)
   (up 6 n) (up 6 D) (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
   (under _ _ _ h) (under _ _ _ z) (under _ _ _ (and_left _ _ _ old))
   (under _ _ _ (and_left _ _ _ (and_right _ _ _ old))) (here _ _)) as next end.
 exact (and_right _ _ _ (and_right _ _ _ next)).
Defined.
Definition sort_valid G P seed g a i n D (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (gr:derives G (grade P a i))
 (ty:derives G (typing (ArithmeticFusedFutureEntry.readout (W.core P)) n D (sort a) (sort (nc 0)))):
 derives G (Gr.validity P seed g (Raw.node Zero n D (sort a) (sort (nc 0)))).
Proof.
 pose (b:=Raw.limit P).
 pose proof (push 5 b G _ m) as hm;unfold raise in hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm.
 pose proof (push 5 b G _ gr) as zg;unfold raise in zg;rewrite fact_rename in zg.
 pose proof (push 5 b G _ ty) as ht;unfold raise in ht;rewrite typing_rename in ht.
 apply introduce,imp_intro.
 match goal with |- derives (?p::?J) _=>pose proof (here J p) as path end.
 unfold up in path;rewrite Raw.node_ren in path.
 pose proof (forget_lookup _ _ _ _ (Gr.forget _ _ _ _ _ _ path)) as raw.
 pose proof (ArithmeticFusedPathSort.on_path _ (W.up0 5 P) (up 5 a) (up 5 i) Zero (up 5 n) (up 5 D) _
  (under _ _ _ hm) (under _ _ _ zg) (under _ _ _ ht) raw) as at_end.
 apply (sort_terminal _ (W.up0 5 P) (up 5 a) (up 5 i));[apply under;exact hm|apply under;exact zg|].
 eapply ArithmeticFusedPathSort.extract;[exact (and_left _ _ _ (and_right _ _ _ raw))|exact at_end].
Defined.

Definition node_bound G s v t A u V (h:derives G (start s v))
 (out:derives G (joined (local s v) t A u V)):
 derives G (Le (Result.root (local s v) u V) (Raw.limit (worlds s v))).
Proof.
 pose proof (ArithmeticFusedFutureGuardedLeaves.context_scope G s v h) as cx.
 assert (m:derives G (ArithmeticTypingOffsetSetup.conditions (target s)))
   by (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 assert (fit:forall x,derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) (depth v) x)->
   derives G (Le x (Raw.box (worlds s v)))).
 { intros x sc;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Scope [depth v;x] 1 sc)|].
   eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))|].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick. }
 assert (fit_context:forall i,derives G (Le (nth i [depth v;context v] Zero) (Raw.box (worlds s v)))).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [depth v;context v] i cx)|].
   eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ m)|].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick. }
 apply Raw.node_bound;[apply zero|eapply transitive;[exact (fit_context 0)|apply ArithmeticAdditionCancellation.extend_right]|
   exact (fit_context 1)|apply fit;field (and_left _ _ _ (and_right _ _ _ out))|
   apply fit;field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ out)))].
Defined.

Definition sort_at G s v seed g a i A u V (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (classifier_eq:derives G (Eq (sort (nc 0)) A)) (out:derives G (joined (local s v) (sort a) A u V)):
 derives G (Gr.validity (worlds s v) seed g (Result.root (local s v) u V)).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 pose proof (ArithmeticFusedBinderAssembly.functional _ (K s) ltac:(field (and_left _ _ _ rr))) as functional.
 assert (eu:derives G (Eq (sort a) u)) by
   (eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
     (Succ Zero) (depth v) (env v));[exact functional|field (and_left _ _ _ (and_right _ _ _ out))]).
 assert (ev:derives G (Eq (sort (nc 0)) V)).
 { eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
     (Succ Zero) (depth v) (env v));[exact functional|].
   eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ out))))].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact classifier_eq|split;[apply eq_reflexivity|exact tt]]]]]. }
 assert (m:derives G (ArithmeticTypingOffsetSetup.conditions (target s)))
   by (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 assert (ty:derives G (typing (ArithmeticFusedFutureEntry.readout (target s)) (depth v) (context v) (sort a) (sort (nc 0)))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ out))))].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact eu|split;[apply symmetry;exact ev|exact tt]]]]. }
 pose proof (sort_valid G (worlds s v) seed g a i (depth v) (context v) m
   (ArithmeticFusedFutureGuardedLeaves.source_numeral _ _ _ _ _ h num) ty) as literal.
 pose proof (eq_subst G (Raw.node Zero (depth v) (context v) (sort a) (sort (nc 0))) (Result.root (local s v) u V) (Gr.validity (W.ren S (worlds s v)) (shift_term seed) (shift_term g) (Var 0))) as move.
 unfold inst in move;rewrite !Gr.validity_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in move.
 apply move;[|exact literal];unfold Result.root,Raw.node.
 apply ArithmeticCallArguments.tuple_equal;[reflexivity|]. intros [|[|[|[|[|j]]]]] hi;cbn;try lia;first [apply eq_reflexivity|exact eu|exact ev].
Defined.
Definition sort_point G s v seed g a A u V (h:derives G (start s v))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (sort a) A))
 (out:derives G (joined (local s v) (sort a) A u V)):
 derives G (Result.point (local s v) (worlds s v) seed g (sort a) A u V).
Proof.
 apply and_intro;[exact out|apply and_intro;[exact (node_bound _ _ _ _ _ _ _ h out)|]].
 eapply (ArithmeticFusedFutureLeaves.read _ false (classifier s) (arity v) (domain v) a A);[field h|exact ty|].
 intros J f move i gr classifier_eq.
 pose proof (move _ h) as started;rewrite start_ren in started.
 pose proof (move _ out) as pair;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in pair.
 unfold Result.root;rewrite Gr.validity_ren,Raw.node_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 apply (sort_at _ (move_setup f s) (move_frame f v) (rename_term f seed) (rename_term f g) (rename_term f a) i (rename_term f A)).
 - exact started.
 - rewrite <-class_ren;exact gr.
 - exact classifier_eq.
 - exact pair.
Defined.
Definition upgrade_sort G s v seed g a A b (h:derives G (start s v))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (sort a) A))
 (out:derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v) b (sort a) A)):
 derives G (Result.result (local s v) (worlds s v) b seed g (sort a) A).
Proof.
 pose proof (push 2 b G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 2 b G _ ty) as tt;unfold raise in tt;rewrite typing_rename,class_ren,ArithmeticArgumentPruning.unary_rename in tt.
 unfold Result.result,ArithmeticFusedFutureGuardedResult.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 b);[|exact out].
 change (ArithmeticFusedFutureWorldEnvironment.lift 2 (local s v)) with
   (ArithmeticFusedFutureWorldEnvironment.ren (fun j=>2+j) (local s v)) in *.
 change (W.up0 2 (worlds s v)) with (W.ren (fun j=>2+j) (worlds s v)).
 change (up 2 (sort a)) with (rename_term (fun j=>2+j) (sort a)) in *.
 rewrite local_ren,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren.
 apply (sort_point _ (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 seed) (up 2 g) (up 2 a) (up 2 A) (Var 1) (Var 0));[apply under;exact hh|apply under;exact tt|eapply and_left;apply here].
Defined.

(** The physical frame and operational sort result both come from the actual
    normalized source row and the same sixteen frame coordinates. *)
Definition sort_at_frame G s k0 n0 w e Z a k C seed g code A
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (common:derives G (ArithmeticFusedFutureFamilyInstance.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s)))
 (ty:derives G (typing (origin s) k C (sort code) A))
 (state:derives G (ArithmeticFusedFutureFrameFamily.state (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z) a k C))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z) k (sort code))):
 let P:=ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z in
 derives G (Result.result (ArithmeticFusedFutureFrameFamily.local P a k C) (ArithmeticFusedFutureFrameFamily.worlds P)
   (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed g (sort code) A).
Proof.
 pose proof (ArithmeticFusedFutureFamilyInstance.restore _ _ _ _ _ _ _ _ _ _ common state) as ready.
 pose (s1:=ArithmeticFusedFutureFamilyInstance.at_setup s a).
 pose (v1:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 e a k C).
 pose proof (ArithmeticFusedFutureSourceNormality.original G s1 v1 _ _ mo ready ty) as reserved.
 pose proof (ArithmeticFusedFutureTypingDepth.original_fact _ _ _ _ _ ready reserved) as typed.
 pose proof (ArithmeticFusedFutureFamilyLeaves.leaf_at G s k0 n0 w e Z a k C false code A hw hm mo fund common small paid ty state nf) as old.
 rewrite ArithmeticFusedFutureFamilyInstance.same_result in old.
 exact (upgrade_sort G s1 v1 seed g code A _ ready typed old).
Defined.

(** A retained environment variable stores its numeral and lookup in the
    high observer. Its computed subject scope bounds the literal numeral;
    the root lookup certificate brings its classifier to the small table. *)
Definition retained_variable_point G P n D u V a i
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (scope:derives G (ArithmeticTypingOffsetOrigin.type_scope (W.core P) n u))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (W.core P) D))
 (row:derives G (ArithmeticPrefixVariableSyntax.point (Q.out_bound (W.core P)) (Q.out_original (W.core P))
   n D u V a i)):
 derives G (ArithmeticFusedScopedVariable.value P n D u V).
Proof.
 pose (sub:=Q.substitutions (W.core P)).
 pose (b:=ArithmeticOffsetSubstitutionSetup.source_bound sub).
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ m) as ms.
 apply (ArithmeticFusedScopedVariable.pack _ P n D u V a i).
 apply and_intro;[exact (and_left _ _ _ row)|apply and_intro].
 - eapply (ArithmeticNaturalHeadRecovery.bounded _ (Q.out_bound (W.core P)) (Q.out_original (W.core P))
     (Q.offset_bound (W.core P)) (ArithmeticOffsetSubstitutionSetup.offset_syntax sub) a i b).
   + exact (ArithmeticTypingOffsetModels.target_original _ _ m).
   + exact (ArithmeticTypingOffsetOperations.offset_original _ _ m).
   + eapply transitive;[apply ArithmeticNumericEnvelopes.head_bound,ArithmeticNumericEnvelopes.value_envelope|].
     eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.numeric_limit,ArithmeticAdditionCancellation.extend_right|].
     exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ ms).
   + field row.
   + eapply transitive with (t:=u);[|apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Scope [n;u] 1 scope)].
     eapply right_equality;[apply symmetry;exact (and_left _ _ _ row)|].
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
 - apply and_intro;[exact (ArithmeticFusedLookupRecovery.use _ _ D i V lookups ltac:(field row))|field row].
Defined.
Definition retained_variable G P seed g n D u V bound
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (scope:derives G (ArithmeticTypingOffsetOrigin.type_scope (W.core P) n u))
 (lookups:derives G (ArithmeticFusedLookupRecovery.lookups (W.core P) D))
 (entry:derives G (ArithmeticPrefixVariableSyntax.entry (Q.out_bound (W.core P)) (Q.out_original (W.core P))
   bound n D u V)):
 derives G (Gr.validity P seed g (Raw.node Zero n D u V)).
Proof.
 apply Gr.restrict;apply ArithmeticFusedScopedVariablePaths.valid;[exact m|].
 pose proof (push 2 bound G _ m) as mm;unfold raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (push 2 bound G _ scope) as sc;unfold raise in sc;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in sc.
 pose proof (push 2 bound G _ lookups) as l;unfold raise in l;rewrite ArithmeticFusedLookupRecovery.lookups_ren in l.
 eapply (eliminate 2 bound);[|exact entry].
 unfold raise;rewrite ArithmeticFusedScopedVariable.value_ren.
 apply (retained_variable_point _ (W.up0 2 P) (up 2 n) (up 2 D) (up 2 u) (up 2 V) (Var 1) (Var 0));
 [apply under;exact mm|apply under;exact sc|apply under;exact l|apply here].
Defined.

(** A frame with one unit of reach can fund either request singly. The
    two-unit sum requires charging the terminal query to the same window. *)
Definition exhausted_window G :
 derives G (And (Le (Succ Zero) (Succ Zero))
   (Not (Le (Add (Succ Zero) (Succ Zero)) (Succ Zero)))).
Proof.
 apply and_intro;[apply reflexive|apply imp_intro].
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply left_equality;[|apply here]. eapply transitivity;[apply arithmetic,addition_successor|].
 apply successor,arithmetic,addition_zero.
Defined.
End ArithmeticFusedGradedLeaves.
Print Assumptions ArithmeticFusedGradedLeaves.node_bound.
Print Assumptions ArithmeticFusedGradedLeaves.sort_at_frame.
Print Assumptions ArithmeticFusedGradedLeaves.retained_variable.
Print Assumptions ArithmeticFusedGradedLeaves.exhausted_window.
