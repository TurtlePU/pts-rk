(** A unit map at any cutoff preserves the compact non-lambda images of an
    actual closure. Reconstruct the old lookup at the same index, then use
    the worker's ordinary map to compare its value with the new lookup. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup
 ArithmeticEnvironmentLookupTotality ArithmeticMappedLookupAgreement ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedClosureShiftPrice ArithmeticFusedClosureShiftModels
 ArithmeticFusedSpineImages ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosureBudget ArithmeticFusedCapturedMemory.
Module ArithmeticFusedCapturedReindexImages.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module N:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module S:=ArithmeticFusedSpineImages.ArithmeticFusedSpineImages.
Module M:=ArithmeticFusedClosureShiftModels.ArithmeticFusedClosureShiftModels.
Local Abbreviation K:=C.source.
Local Abbreviation tr:=C.transport.
Local Abbreviation rn:=rename_term.
Local Abbreviation D:=ArithmeticFusedClosureShiftPrice.seed.
Local Abbreviation cost:=ArithmeticFusedClosureShiftPrice.cost.
Local Abbreviation bnd:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation get:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation scoped:=ArithmeticTypedEnvironmentSyntax.scoped.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].

Definition two G W c k E F i x y (m:derives G (C.conditions W)) (map0:derives G (T.mapped (tr W) c E F))
 (before:derives G (S.images (K W) k E)) (bound:derives G (Le (Succ i) k))
 (gx:derives G (get (K W) E i x)) (gy:derives G (get (K W) F i y)):derives G (Not (lam y)).
Proof.
 pose proof (C.transport_conditions _ _ m) as mt.
 pose proof (ArithmeticMappedLookupAgreement.lookup_naturality G (T.base (tr W)) (T.lookup_bound (tr W)) (T.lookup_table (tr W))
   c E F i x y (T.map_conditions _ _ mt) (T.lookup_model _ _ mt) (T.lookup_capacity _ _ mt) map0
   (ArithmeticWorkerConstructionOperations.export_source G W ArithmeticHereditaryProgram.EnvGet [E;i;x] m gx)
   (ArithmeticWorkerConstructionOperations.export_source G W ArithmeticHereditaryProgram.EnvGet [F;i;y] m gy)) as shift0.
 apply imp_intro;eapply imp_elim;[apply under;exact (S.use _ _ _ _ _ _ before bound gx)|].
 eapply ArithmeticTypedShiftLambda.reflect;[apply under;exact (T.completion_model _ _ mt)|apply under;exact shift0|apply here].
Defined.
Definition data W b c n k E F:=And (C.conditions W) (And (Le n b) (And (Le k b) (And (Le E b)
 (And (scoped (K W) n k E) (And (S.images (K W) k E) (T.mapped (tr W) c E F)))))).
Lemma data_ren W b c n k E F f:rename_formula f (data W b c n k E F)=data
 (C.rename_parameters f W) (rn f b) (rn f c) (rn f n) (rn f k) (rn f E) (rn f F).
Proof. unfold data;cbn [rename_formula];rewrite C.conditions_rename,ArithmeticTypedEnvironmentSyntax.scoped_rename,S.images_ren,T.mapped_rename;reflexivity. Qed.
Definition point G W b X c n k E F i y (models:derives G (M.models (K W) b X))
 (h:derives G (data W b c n k E F)) (bound:derives G (Le (Succ i) k)) (gy:derives G (get (K W) F i y)):
 derives G (Not (lam y)).
Proof.
 pose proof (M.scope G (K W) b X models n k E ltac:(field h) ltac:(field h) ltac:(field h) ltac:(field h)) as old_scope.
 pose proof (ArithmeticEnvironmentLookupTotality.lookup_total G (D b) (N.syntax_table (K W)) (Succ (N.syntax_bound (K W))) X
  (N.worker_bound (K W)) (N.worker_table (K W)) E n k i ltac:(field models)
  (N.worker_model _ _ (and_left _ _ _ models))
  ltac:(eapply transitive with (t:=cost b);[unfold cost;ArithmeticFusedZeroSelection.pick|field models]) old_scope bound) as have.
 pose proof (renaming _ _ Datatypes.S h) as hh;rewrite data_ren in hh.
 pose proof (renaming _ _ Datatypes.S bound) as bi.
 pose proof (renaming _ _ Datatypes.S gy) as yy;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in yy.
 eapply ex_elim;[exact have|];unfold shift_formula,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply (two _ (C.rename_parameters Datatypes.S W) (shift_term c) (shift_term k) (shift_term E) (shift_term F) (shift_term i) (Var 0));
  [apply under;field hh|apply under;field hh|apply under;field hh|apply under;exact bi|exact (and_right _ _ _ (here _ _))|apply under;exact yy].
Defined.
Definition at_model G W b X c n k E F (models:derives G (M.models (K W) b X)) (h:derives G (data W b c n k E F)):
 derives G (S.images (K W) k F).
Proof.
 pose (w:=N.worker_bound (K W)).
 pose proof (push 2 w G _ h) as hh;unfold raise in hh;rewrite data_ren in hh.
 pose proof (push 2 w G _ models) as mm;unfold raise in mm;rewrite M.models_ren in mm.
 apply introduce,imp_intro,imp_intro.
 eapply (point _ (C.up_parameters 2 W) (up 2 b) (up 2 X) (up 2 c) (up 2 n) (up 2 k) (up 2 E) (up 2 F) (Var 1));
   [do 2 apply under;exact mm|do 2 apply under;exact hh|apply under,here|apply here].
Defined.
Definition transported G J W m c n k E F (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m))
 (h:derives G (data W (bnd m) c n k E F)):derives G (S.images (K W) k F).
Proof.
 apply (M.allocate G J (K W) m (S.images (K W) k F) room).
 intros H f move X mx;rewrite S.images_ren.
 pose proof (move _ h) as hh;rewrite data_ren in hh;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in hh.
 exact (at_model H (C.rename_parameters f W) (bnd (rn f m)) X (rn f c) (rn f n) (rn f k) (rn f E) (rn f F) mx hh).
Defined.
Definition captured G J W O P Q m tick n D0 t V q k C0 E t0 B c F (worker:derives G (C.conditions W))
 (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) (bn:derives G (Le n (bnd m)))
 (bk:derives G (Le k (bnd m))) (mp:derives G (T.mapped (tr W) c E F))
 (origin:derives G (ArithmeticFusedCapturedMemory.origin_point O (K W) P Q m tick n D0 t V q k C0 E t0 B)):
 derives G (S.images (K W) k F).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ origin))) as env.
 pose proof (and_left _ _ _ env) as entries.
 eapply transported;[exact room|].
 apply and_intro;[exact worker|apply and_intro;[exact bn|apply and_intro;[exact bk|apply and_intro]]].
 - exact (ArithmeticFusedClosureBudget.bound G m q E (and_left _ _ _ origin) (and_left _ _ _ entries)).
 - apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ entries)))|apply and_intro;[field entries|exact mp]].
Defined.
End ArithmeticFusedCapturedReindexImages.
Print Assumptions ArithmeticFusedCapturedReindexImages.transported.
Print Assumptions ArithmeticFusedCapturedReindexImages.captured.
