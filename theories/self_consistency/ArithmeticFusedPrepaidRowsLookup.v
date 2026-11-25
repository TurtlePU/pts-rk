(** A hidden variable domain at its original grade. The retained envelope
    supplies the declaration's value and classifier in the same environment.
    The compact rows identify the returned value and the literal classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticModelCarrier ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetLeaves ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedAtomicInterpretation ArithmeticJointEnvironment
 ArithmeticFusedClosureEnvironment ArithmeticFusedAtomicAppendBudget ArithmeticFusedFutureLeaves ArithmeticFusedCapturedNumerics
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedSupportedRows ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedZeroSelection.
Module ArithmeticFusedPrepaidRowsLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module S:=ArithmeticSupportedEnvironmentSyntax.ArithmeticSupportedEnvironmentSyntax.
Module I:=ArithmeticSupportedAtomicInterpretation.ArithmeticSupportedAtomicInterpretation.
Module F:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation rn:=rename_term.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Local Abbreviation var:=(ArithmeticCheckerProgram.unary TVar).
Local Abbreviation cap:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation natf O a i:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Natural [a;i]).
Local Abbreviation env:=ArithmeticFusedClosureEnvironment.enveloped.
Local Abbreviation k0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Definition data K J n D E y c:=And (replaced K Zero n E (sort c) (sort c)) (typing J n D y (sort c)).
Lemma data_ren K J n D E y c f:rename_formula f (data K J n D E y c)=data (rename_parameters f K)
 (rename_parameters f J) (rn f n) (rn f D) (rn f E) (rn f y) (rn f c).
Proof. unfold data;cbn [rename_formula];rewrite replaced_rename,typing_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Definition chosen G K J P Q b n D E a i c k C u V y
 (model:derives G (conditions K)) (frame:derives G (I.frame Q J b n D Zero n D))
 (bu:derives G (Le u b)) (bv:derives G (Le V b)) (num:derives G (natf K a i))
 (st:derives G (S.value P Q K b Zero k C n D Zero n D E i (sort c) u V))
 (raw:derives G (replaced K Zero n E (var a) y)):derives G (data K J n D E y c).
Proof.
 pose proof (ArithmeticFusedBinderAssembly.functional G K model) as func.
 pose proof (and_left _ _ _ (and_right _ _ _ st)) as rc.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value _ _ _ _ _ _ _ func rc) as same.
 pose proof (ArithmeticHereditaryFunctionLeaves.variable_value _ _ _ _ _ _ _ _ _ func num (and_left _ _ _ st) raw) as name.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact rc]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply ArithmeticEquality.symmetry;exact same|exact tt]]]]].
 - eapply ArithmeticTypingOffsetLeaves.values_transport;[apply ArithmeticEquality.symmetry;exact name|exact same|].
   exact (I.typed _ _ _ _ _ _ _ _ _ _ _ frame bu bv (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
Defined.
Definition lookup G O K J P Q m q k C n D E a i c y
 (model:derives G (conditions K)) (frame:derives G (I.frame Q J (cap m) n D Zero n D))
 (old:derives G (env O P Q K m q k C n D E)) (num:derives G (natf K a i))
 (in_range:derives G (Le (Succ i) k)) (entry:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i (sort c)))
 (raw:derives G (replaced K Zero n E (var a) y)):derives G (data K J n D E y c).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ old))) as stored.
 pose proof (S.use_entries G O P Q K (cap m) Zero k C n D Zero k C n D E i (sort c)
  (and_right _ _ _ (and_right _ _ _ stored)) in_range entry) as found.
 pose (b:=cap m). pose (f:=fun i:nat=>2+i).
 pose proof (push 2 b G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 b G _ frame) as ff;unfold raise in ff;rewrite I.frame_ren in ff.
 pose proof (push 2 b G _ num) as zz;unfold raise in zz;rewrite ArithmeticCheckerFacts.fact_rename in zz.
 pose proof (push 2 b G _ raw) as rr;unfold raise in rr;rewrite replaced_rename,ArithmeticArgumentPruning.unary_rename in rr.
 eapply (eliminate 2 b);[|exact found];unfold raise;rewrite data_ren.
 eapply (chosen _ (up_parameters 2 K) (up_parameters 2 J) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
   (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (up 2 b) (up 2 n) (up 2 D) (up 2 E) (up 2 a)
   (up 2 i) (up 2 c) (up 2 k) (up 2 C) (Var 1) (Var 0));
 [apply under;exact mm|apply under;exact ff|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 b G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 b G 0 ltac:(lia))|apply under;exact zz| |apply under;exact rr].
 unfold up;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here.
Defined.

Definition physical G O s v w Z (ready:F.ready G s v w Z) P q k C E a c y
 (model:derives G (conditions O)) (width0:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (old:derives G (env O P (ArithmeticFusedCapturedPrefix.target s v) (k0 s) (bound s) q k C (depth v) (context v) E))
 (original:derives G (typing O k C (var a) (sort c)))
 (raw:derives G (replaced (k0 s) Zero (depth v) E (var a) y)):derives G (data (k0 s) (interpretation s) (depth v) (context v) E y c).
Proof.
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ (F.facts ready F.Started)) as m.
 assert (bounds:derives G (Le (syntax_bound O) (syntax_bound (k0 s)))).
 { eapply transitive;[apply ArithmeticFusedCapturedNumerics.syntax_old|eapply transitive;[exact width0|]].
   exact (ArithmeticFusedCapturedNumerics.width_syntax G s (F.facts ready F.Funding)). }
 eapply (ArithmeticFusedFutureLeaves.read G true O k C a (sort c));[exact model|exact original|].
 intros H f mv i num vx;rewrite data_ren.
 pose (s':=move_setup f s);pose (v':=move_frame f v).
 pose proof (F.transport _ _ f s v w Z mv ready) as next.
 pose proof (mv _ old) as oo;rewrite ArithmeticFusedClosureEnvironment.enveloped_ren,ArithmeticFusedCapturedPrefix.target_ren in oo.
 pose proof (mv _ raw) as rr;rewrite replaced_rename,ArithmeticArgumentPruning.unary_rename in rr.
 pose proof (mv _ m) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ model) as mo;rewrite conditions_rename in mo.
 rewrite interp_ren. eapply (lookup _ (rename_parameters f O) (k0 s') (interpretation s') _
   (ArithmeticFusedCapturedPrefix.target s' v') (bound s') (rn f q) (rn f k) (rn f C) (depth v') (context v')
   (rn f E) (rn f a) i (rn f c)).
 - exact mm.
 - exact (ArithmeticFusedCapturedSupportedRows.identity_frame _ s' v' (rn f w) (rn f Z) next).
 - exact oo.
 - eapply ArithmeticModelCarrier.original_fact;[exact (mv _ bounds)|exact (original_model _ _ mo)|exact (original_model _ _ mm)|exact num].
 - exact (and_right _ _ _ vx).
 - pose proof (and_left _ _ _ vx) as l;rewrite ArithmeticArgumentPruning.unary_rename in l;exact l.
 - exact rr.
Defined.
Definition joint G O P Q K J m q k C n D E
 (frame:derives G (I.frame Q J (cap m) n D Zero n D))
 (old:derives G (env O P Q K m q k C n D E)):
 derives G (ArithmeticJointEnvironment.environment O K J (cap m) Zero k C n D E).
Proof.
 pose proof (and_right _ _ _ (and_left _ _ _ old)) as state.
 eapply (I.environment G O P Q K J (cap m) Zero k C n D Zero k C n D E);
 [exact frame|exact (and_right _ _ _ state)|exact (and_left _ _ _ state)].
Defined.
Definition physical_joint G O P s v w Z (ready:F.ready G s v w Z) q k C E
 (captured:derives G (env O P (ArithmeticFusedCapturedPrefix.target s v) (k0 s) (bound s) q k C (depth v) (context v) E)):
 derives G (ArithmeticJointEnvironment.environment O (k0 s) (interpretation s) (cap (bound s))
   Zero k C (depth v) (context v) E).
Proof. eapply joint;[exact (ArithmeticFusedCapturedSupportedRows.identity_frame _ s v w Z ready)|exact captured]. Defined.
End ArithmeticFusedPrepaidRowsLookup.
Print Assumptions ArithmeticFusedPrepaidRowsLookup.physical.
Print Assumptions ArithmeticFusedPrepaidRowsLookup.physical_joint.
