(** Atomic append_for mode preserves the same classifier envelope index. Newest
    lookup uses the actual argument classifier; older_for mode lookups retain their
    same replacement value, including every enclosing source shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLookupViews ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticFusedClosureClassifiers ArithmeticFusedClosureBudget ArithmeticFusedRankOneReplaySyntax ArithmeticVariableListBounds ArithmeticCallEnvelope
 ArithmeticFusedMixedTelescope ArithmeticFusedFutureZeroAppend ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly.
Module ArithmeticFusedClosureClassifierAppend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Definition inputs_for mode O W N J S Q b m q k C n D E A u V:=And
 (ArithmeticFusedFutureZeroAppend.ready_for mode O W N J S Q b k C n D E A u V)
 (And (ArithmeticFusedClosureClassifiers.all O (K W) m q k C n E) (Le V (val m))).
Lemma inputs_ren_for mode O W N J S Q b m q k C n D E A u V f:rename_formula f (inputs_for mode O W N J S Q b m q k C n D E A u V)=inputs_for mode
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W) (rename_parameters f N) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f b) (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D)
 (rename_term f E) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold inputs_for;cbn [rename_formula];rewrite (ArithmeticFusedFutureZeroAppend.ready_ren_for mode),
 ArithmeticFusedClosureClassifiers.all_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Definition agree G N m q n E A V X (MN:derives G (conditions N))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced N Zero n E A V))
 (RX:derives G (ArithmeticTypedEnvironmentSyntax.replaced N Zero n E A X))
 (HV:derives G (stored (val m) q V)):derives G (stored (val m) q X).
Proof. exact (ArithmeticFusedClosureBudget.equal G (val m) q V X
 (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker N) Zero n E A V X
 (ArithmeticFusedBinderAssembly.functional G N MN) RV RX) HV). Defined.
Definition newest_for mode G O W N J S Q b m q k C n D E A u V i B X
 (IN:derives G (inputs_for mode O W N J S Q b m q k C n D E A u V))
 (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O (ext C A) i B))
 (SH:derives G (ArithmeticFusedMixedTelescope.shift O A B))
 (RX:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n (ext E u) B X)):
 derives G (stored (val m) (Succ q) X).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ IN)) as M.
 eapply (agree G (K W) m (Succ q) n (ext E u) B V X);
 [exact (ArithmeticFusedMixedTelescope.worker_for mode _ O W N J b k C n D E A u V M)|
 exact (ArithmeticFusedMixedTelescope.shifted_for mode _ O W N J b k C n D E A u V i B A V M LK SH ltac:(field M))|
 exact RX|apply ArithmeticVariableListBounds.field_envelope;field IN].
Defined.
Definition older_value_for mode G O W N J S Q b m q k C n D E A u V i B X j T Y
 (IN:derives G (inputs_for mode O W N J S Q b m q k C n D E A u V))
 (BI:derives G (Le (Succ j) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O (ext C A) i B))
 (OLD:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C j T))
 (SH:derives G (ArithmeticFusedMixedTelescope.shift O T B))
 (RY:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E T Y))
 (RX:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n (ext E u) B X)):
 derives G (stored (val m) (Succ q) X).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ IN)) as M.
 pose proof (ArithmeticFusedClosureClassifiers.use G O (K W) m q k C n E j T Y ltac:(field IN) BI OLD RY) as HY.
 eapply (agree G (K W) m (Succ q) n (ext E u) B Y X);
 [exact (ArithmeticFusedMixedTelescope.worker_for mode _ O W N J b k C n D E A u V M)|
 exact (ArithmeticFusedMixedTelescope.shifted_for mode _ O W N J b k C n D E A u V i B T Y M LK SH RY)|exact RX|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticVariableListBounds.monotone,ArithmeticOrderDeductions.successor_right,reflexive|exact HY].
Defined.
Definition older_for mode G O W N J S Q b m q k C n D E A u V i B X j T
 (IN:derives G (inputs_for mode O W N J S Q b m q k C n D E A u V))
 (BI:derives G (Le (Succ j) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O (ext C A) i B))
 (OLD:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C j T))
 (SH:derives G (ArithmeticFusedMixedTelescope.shift O T B))
 (RX:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n (ext E u) B X)):
 derives G (stored (val m) (Succ q) X).
Proof.
 pose proof (and_left _ _ _ IN) as H.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries G O S Q (K W) b Zero k C n D Zero k C n D E j T
 (and_left _ _ _ (and_right _ _ _ H)) BI OLD) as EX.
 pose proof (push 2 b G _ IN) as PI;unfold raise in PI;rewrite (inputs_ren_for mode) in PI.
 pose proof (push 2 b G _ BI) as PB.
 pose proof (push 2 b G _ LK) as PL;unfold raise in PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename,ArithmeticBinaryConstructors.binary_rename in PL.
 pose proof (push 2 b G _ OLD) as PO;unfold raise in PO;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PO.
 pose proof (push 2 b G _ SH) as PS;unfold raise in PS;rewrite ArithmeticFusedMixedTelescope.shift_ren in PS.
 pose proof (push 2 b G _ RX) as PR;unfold raise in PR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in PR.
 eapply (eliminate 2 b);[|exact EX];unfold raise;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
 eapply (older_value_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 W) (up_parameters 2 N) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 S) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 b) (up 2 m) (up 2 q) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 V)
 (up 2 i) (up 2 B) (up 2 X) (up 2 j) (up 2 T) (Var 0));
 [apply under;exact PI|apply under;exact PB|apply under;exact PL|apply under;exact PO|apply under;exact PS|
 eapply and_left;eapply and_right;apply here|apply under;exact PR].
Defined.
Definition entry_for mode G O W N J S Q b m q k C n D E A u V i B X
 (IN:derives G (inputs_for mode O W N J S Q b m q k C n D E A u V))
 (BI:derives G (Le (Succ i) (Succ k))) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O (ext C A) i B))
 (RX:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n (ext E u) B X)):
 derives G (stored (val m) (Succ q) X).
Proof.
 pose (c:=syntax_bound O);pose proof (and_left _ _ _ (and_left _ _ _ IN)) as M.
 pose proof (push 2 c G _ IN) as PI;unfold raise in PI;rewrite (inputs_ren_for mode) in PI.
 pose proof (push 2 c G _ BI) as PB.
 pose proof (push 2 c G _ LK) as PL;unfold raise in PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename,ArithmeticBinaryConstructors.binary_rename in PL.
 pose proof (push 2 c G _ RX) as PR;unfold raise in PR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in PR.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G (syntax_bound O) (syntax_table O) C A i B
 (original_model _ O ltac:(field M)) LK)| |].
 - eapply (newest_for mode _ O W N J S Q b m q k C n D E A u V i B X);
   [apply under;exact IN|apply under;exact LK|eapply and_right;apply here|apply under;exact RX].
 - eapply (eliminate 2 c);[|apply here];unfold raise;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
   match goal with |-derives (?H::?L) _=>assert (weak:forall F,derives (context 2 c G) F->derives (H::L) F)
   by (intros F HF;apply under;refine (weaken _ _ _ _ HF);apply context_inclusion;intros a Ha;right;exact Ha) end.
   eapply (older_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 W) (up_parameters 2 N) (up_parameters 2 J)
   (ArithmeticTypingOffsetParameters.up_parameters 2 S) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
   (up 2 b) (up 2 m) (up 2 q) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 V)
   (up 2 i) (up 2 B) (up 2 X) (Var 0) (Var 1));
   [exact (weak _ PI)| |exact (weak _ PL)|eapply and_left;eapply and_right;apply here|
   eapply and_right;eapply and_right;apply here|exact (weak _ PR)].
   apply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply successor;eapply and_left;apply here|exact (weak _ PB)].
Defined.
Definition append_for mode G O W N J S Q b m q k C n D E A u V
 (IN:derives G (inputs_for mode O W N J S Q b m q k C n D E A u V)):
 derives G (ArithmeticFusedClosureClassifiers.all O (K W) m (Succ q) (Succ k) (ext C A) n (ext E u)).
Proof.
 pose (B:=ArithmeticFusedClosureClassifiers.box O (K W)).
 pose proof (push 3 B G _ IN) as PI;unfold raise in PI;rewrite (inputs_ren_for mode) in PI.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (entry_for mode _ (up_parameters 3 O) (ArithmeticWorkerConstructionSetup.up_parameters 3 W) (up_parameters 3 N) (up_parameters 3 J)
 (ArithmeticTypingOffsetParameters.up_parameters 3 S) (ArithmeticTypingOffsetParameters.up_parameters 3 Q)
 (up 3 b) (up 3 m) (up 3 q) (up 3 k) (up 3 C) (up 3 n) (up 3 D) (up 3 E) (up 3 A) (up 3 u) (up 3 V)
 (Var 2) (Var 1) (Var 0));[do 3 apply under;exact PI|do 2 apply under;apply here|apply under,here|apply here].
Defined.

Definition inputs_ren:=inputs_ren_for false.
Definition inputs:=inputs_for false.
Definition newest:=newest_for false.
Definition older_value:=older_value_for false.
Definition older:=older_for false.
Definition entry:=entry_for false.
Definition append:=append_for false.
End ArithmeticFusedClosureClassifierAppend.
Print Assumptions ArithmeticFusedClosureClassifierAppend.older.
Print Assumptions ArithmeticFusedClosureClassifierAppend.append.
Print Assumptions ArithmeticFusedClosureClassifierAppend.append_for.
