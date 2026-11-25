(** Residual validity for an original declaration's named pair in the
    already mapped compact environment. Both offsets use the same unit map
    and the actual destination rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturality ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedReindexRow ArithmeticFusedCapturedCompactImage ArithmeticFusedCapturedReturnEdge
 ArithmeticFusedCapturedSlotEdge ArithmeticFusedCapturedSupportedRows ArithmeticFusedCapturedSupportedEntries
 ArithmeticFusedResidualVariable ArithmeticFusedResidualObservation ArithmeticFusedInsertionPaths ArithmeticFusedAtomicAppendBudget
 ArithmeticSupportedEnvironmentSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedPrepaidMappedSlot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module H:=ArithmeticFusedCapturedSupportedEntries.ArithmeticFusedCapturedSupportedEntries.
Module S:=ArithmeticSupportedEnvironmentSyntax.ArithmeticSupportedEnvironmentSyntax.
Module R:=ArithmeticFusedCapturedSupportedRows.ArithmeticFusedCapturedSupportedRows.
Module F:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Local Abbreviation K p:=(C.source (worker (H.owner p))).
Local Abbreviation n p:=(depth (H.stage p)).
Local Abbreviation D p:=(context (H.stage p)).
Local Abbreviation b p:=(ArithmeticFusedAtomicAppendBudget.budget (bound (H.owner p))).
Local Abbreviation shape p i A u V:=(S.value (H.source_prefix p) (ArithmeticFusedCapturedPrefix.target (H.owner p) (H.stage p)) (K p)
 (b p) Zero (H.count p) (H.original p) (n p) (D p) Zero (n p) (D p) (H.previous p) i A u V).
Local Abbreviation rn:=rename_term.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation one:=(Succ Zero).
Definition result p y B:=ArithmeticFusedResidualObservation.validity
 (W.Parameters (target (H.owner p)) (target_depth (H.stage p)) (H.residual p) (W.price (worlds (H.owner p) (H.stage p))))
 (H.seed p) (H.grade p) (ArithmeticFusedInsertionPaths.node Zero (Succ (n p)) (H.destination p) y B).
Lemma result_ren p y B f:rename_formula f (result p y B)=result (H.ren f p) (rn f y) (rn f B).
Proof. unfold result;rewrite ArithmeticFusedResidualObservation.validity_ren,ArithmeticFusedInsertionPaths.node_ren;
 unfold W.ren;cbn [W.core W.root W.reach W.price];rewrite target_ren;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let end0:=constr:(and_right _ _ _ h) in field end0].

Definition chosen G p w Z (r:H.available G p w Z) i A u V y B (bu:derives G (Le u (b p))) (bv:derives G (Le V (b p)))
 (old:derives G (shape p i A u V))
 (get_new:derives G (get (K p) (H.mapped p) i y))
 (type_new:derives G (replaced (K p) Zero (Succ (n p)) (H.mapped p) A B)):derives G (result p y B).
Proof.
 pose (s:=H.owner p);pose (v:=H.stage p);pose (W0:=worker s).
 pose proof (H.physical r) as ready.
 pose proof (F.facts ready F.Started) as start0;pose proof (F.facts ready F.Funding) as fund.
 pose proof (and_left _ _ _ (and_right _ _ _ fund)) as cm.
 pose proof (H.have r H.World) as edge;pose proof (H.have r H.Map) as mapped.
 pose proof (and_left _ _ _ old) as gu;pose proof (and_left _ _ _ (and_right _ _ _ old)) as rv.
 assert (norm:derives G (ArithmeticHereditaryNormalSyntax.environment (K p) (n p) (H.previous p))) by
    (field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (H.have r H.Old))))).
 pose proof (ArithmeticFusedCapturedReindexRow.lookup_shift G W0 (H.cutoff p) (H.previous p) (H.mapped p) i u y
     cm mapped gu get_new) as term_raw.
 pose proof (ArithmeticHereditaryNaturality.mapped_replace G (C.transport W0) Zero (n p) (H.previous p) A V (H.cutoff p)
   (H.mapped p) B (C.transport_conditions _ _ cm) (H.have r H.Cut) mapped
   (ArithmeticWorkerConstructionOperations.export_source _ W0 ArithmeticHereditaryProgram.Replace _ cm rv)
   (ArithmeticWorkerConstructionOperations.export_source _ W0 ArithmeticHereditaryProgram.Replace _ cm type_new)) as type_raw.
 pose proof (R.unit_offset G s v w Z ready (n p) (D p) (H.insertion0 p) (H.cutoff p) (H.destination p) edge) as offset.
 pose proof (R.old_typed G s v w Z ready (H.source_prefix p) (H.count p) (H.original p) (H.previous p) i A u V bu bv old) as typed.
 pose proof (ArithmeticFusedCapturedSlotEdge.slot G s v (H.seed p) (H.grade p) (n p) (D p) (H.previous p) i u V one
    (H.insertion0 p) (H.cutoff p) (H.destination p) y B (target_depth v) (H.residual p)
    (H.have r H.Slots) gu typed edge (H.have r H.Lookup)
    (offset u y (R.get_scope G s v (n p) (H.previous p) i u start0 fund norm gu) term_raw)
    (offset V B (ArithmeticFusedCapturedReturnEdge.scope_output G s v start0 fund Zero (n p) (H.previous p) A V norm rv) type_raw)
    (reflexive _ _) (H.have r H.Paid)) as ret.
 eapply (ArithmeticFusedResidualVariable.move_root _ _ _ _ (Add (n p) one) (H.destination p) y B);
 [apply ArithmeticFusedCapturedCompactImage.plus_one|apply eq_reflexivity|apply eq_reflexivity|exact (and_right _ _ _ ret)].
Defined.
Definition aligned G p w Z (r:H.available G p w Z) i A y B
 (in_range:derives G (Le (Succ i) (H.count p))) (lk:derives G (lookup (H.observer p) (H.original p) i A))
 (get_new:derives G (get (K p) (H.mapped p) i y))
 (type_new:derives G (replaced (K p) Zero (Succ (n p)) (H.mapped p) A B)):derives G (result p y B).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (H.have r H.Old)))) as old_env.
 pose proof (S.use_entries G (H.observer p) (H.source_prefix p) (ArithmeticFusedCapturedPrefix.target (H.owner p) (H.stage p))
 (K p) (b p) Zero (H.count p) (H.original p) (n p) (D p) Zero (H.count p) (H.original p) (n p) (D p)
 (H.previous p) i A (and_right _ _ _ (and_right _ _ _ old_env)) in_range lk) as found.
 eapply (eliminate 2 (b p));[|exact found];unfold raise;rewrite result_ren.
 pose (f:=fun j:nat=>2+j).
 match goal with |-derives ?J _=>assert (mv:ArithmeticFusedZeroFrameWitnesses.move G J f)
   by (exact (ArithmeticFusedZeroFrameWitnesses.raised 2 (b p) G _)) end.
 eapply (chosen _ (H.ren f p) (rn f w) (rn f Z) (H.transport G _ f p w Z mv r) (rn f i) (rn f A) (Var 1) (Var 0)).
 - pose proof (ArithmeticClauseAssignments.variable_bound 2 (b p) G 1 ltac:(lia)) as h;unfold up in h;
   rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in h;apply under;exact h.
 - pose proof (ArithmeticClauseAssignments.variable_bound 2 (b p) G 0 ltac:(lia)) as h;unfold up in h;
   rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in h;apply under;exact h.
 - exact (eq_rect _ (derives _) (here _ (H.selected p i A)) _ (H.selected_raised p i A)).
 - pose proof (mv _ get_new) as h;rewrite get_rename in h;exact h.
 - pose proof (mv _ type_new) as h;rewrite replaced_rename in h;exact h.
Defined.
End ArithmeticFusedPrepaidMappedSlot.
Print Assumptions ArithmeticFusedPrepaidMappedSlot.aligned.
