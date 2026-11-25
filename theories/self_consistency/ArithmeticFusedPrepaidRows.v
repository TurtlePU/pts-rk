(** Bounded descent on the remembered source's own typing rows. The two
    changing indices count remaining source rows and additional binders.
    A starting grade is stored separately. The observations use actual
    rank-zero rows in the retained compact worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureEntry ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedResidualObservation
 ArithmeticTypedFamilyInvariant ArithmeticFusedStagedSource ArithmeticFusedSourceRange ArithmeticTypingRowDescent
 ArithmeticFusedMemoryActivation ArithmeticFusedTerminalSourceRestart ArithmeticFusedCapturedMemory.
Module ArithmeticFusedPrepaidRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module K:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module F:=ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module I:=ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module S:=ArithmeticFusedStagedSource.ArithmeticFusedStagedSource.
Module T:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module C:=ArithmeticFusedCapturedSlots.ArithmeticFusedCapturedSlots.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.

Record parameters:=Parameters {worker:K.parameters; core:Q.parameters; root:term; price:term; seed:term; initial:term}.
Definition map f p:=Parameters (K.map_parameters f (worker p)) (Q.map_parameters f (core p))
 (f (root p)) (f (price p)) (f (seed p)) (f (initial p)).
Lemma map_ext p f k (same:forall t,f t=k t):map f p=map k p.
Proof. unfold map;f_equal;first [apply K.map_parameters_ext|apply Q.map_parameters_ext|idtac];apply same. Qed.
Lemma map_comp p f k:map f (map k p)=map (fun x=>f (k x)) p.
Proof. unfold map;cbn [worker core root price seed initial];rewrite K.map_parameters_compose,Q.map_parameters_compose;reflexivity. Qed.
Lemma map_id p:map (fun x=>x) p=p.
Proof. destruct p;unfold map;cbn [worker core root price seed initial];rewrite K.map_parameters_identity,Q.map_parameters_identity;reflexivity. Qed.

Definition world p e:=W.Parameters (core p) (root p) e (price p).
Definition limit p:=C.box (worker p) (out (core p)).
Definition point p e g t A n D E u B:=Imp (C.slots (worker p) (out (core p)) (world p e) (seed p) g n D E)
 (Imp (run (worker p) Zero n E t u) (Imp (run (worker p) Zero n E A B)
 (Imp (ty (out (core p)) n D u B) (V.validity (world p e) (seed p) g (node Zero n D u B))))).
Definition spec p e g t A:=alls 5 (limit p) (point (map (rn (fun i=>5+i)) p) (up 5 e) (up 5 g)
 (up 5 t) (up 5 A) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_ren p e g t A n D E u B f:rename_formula f (point p e g t A n D E u B)=
 point (map (rn f) p) (rn f e) (rn f g) (rn f t) (rn f A) (rn f n) (rn f D) (rn f E) (rn f u) (rn f B).
Proof. unfold point;cbn [rename_formula];rewrite C.slots_ren,!ArithmeticTypedEnvironmentSyntax.replaced_rename,
 ArithmeticTypedEnvironmentSyntax.typing_rename,V.validity_ren,ArithmeticFusedInsertionPaths.node_ren;reflexivity. Qed.
Lemma point_sub p e g t A n D E u B f:subst_formula f (point p e g t A n D E u B)=
 point (map (sb f) p) (sb f e) (sb f g) (sb f t) (sb f A) (sb f n) (sb f D) (sb f E) (sb f u) (sb f B).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedCapturedSlotOriginReturn.slots_sub,!ArithmeticTypedEnvironmentSyntax.replaced_subst,
 ArithmeticTypedEnvironmentSyntax.typing_subst,V.validity_sub,ArithmeticFusedScopedPaths.node_sub;reflexivity. Qed.
Lemma spec_ren p e g t A f:rename_formula f (spec p e g t A)=spec (map (rn f) p) (rn f e) (rn f g) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename,
 !map_comp;f_equal;f_equal;apply map_ext;intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma spec_sub p e g t A f:subst_formula f (spec p e g t A)=spec (map (sb f) p) (sb f e) (sb f g) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up,
 !map_comp;f_equal;f_equal;apply map_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma spec_bounded p e g t A:bounded (spec p e g t A).
Proof. apply alls_bounded;unfold point;repeat first [apply C.slots_bounded|apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|
 apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply V.validity_bounded|apply bounded_imp]. Qed.

Record family:=Family {original:K.parameters;data:parameters; reach:term; extra:term}.
Definition action f z:=Family (K.map_parameters f (original z)) (map f (data z)) (f (reach z)) (f (extra z)).
Definition schema:I.signature.
Proof.
 refine {|I.schema_family:=family;I.schema_action:=action;I.schema_origin:=original;
 I.schema_spec:=fun z (_ _:term) t A=>spec (data z) (reach z) (Add (initial (data z)) (extra z)) t A|}.
 - intros p f h same;unfold action;f_equal;first [apply K.map_parameters_ext|apply map_ext|idtac];apply same.
 - intros p f h;unfold action;cbn [original data reach extra];rewrite K.map_parameters_compose,map_comp;reflexivity.
 - intros [o p e g];unfold action;cbn [original data reach extra];rewrite K.map_parameters_identity,map_id;reflexivity.
 - reflexivity.
 - intros;apply spec_bounded.
 - intros;apply spec_ren.
 - intros;apply spec_sub.
Defined.
Definition observation:S.observation.
Proof. refine {|S.payload:=parameters;S.move:=map;S.move_ext:=map_ext;S.move_comp:=map_comp;S.move_id:=map_id;
 S.result_schema:=schema;S.at_grade:=fun F0 p r=>Family (F.origin F0) p (F.reach F0) r|};reflexivity. Defined.
Definition rows literal P p b j:=S.rows observation literal P p Zero b j.
Definition cases G P p b:=S.case_deductions observation G P p Zero b.
Definition budget O e:=Add (ArithmeticFusedMemoryActivation.charge O) e.
Definition remembered O P:=F.Family O (F.fixed P) (F.source_prefix P) (F.independent P) (F.base P)
 (F.logarithm P) (F.horizon P) (F.entry_size P) (F.reach P) (F.box P).

Definition change_grade G p e g h t A (eq:derives G (Eq g h)) (old:derives G (spec p e g t A)):
 derives G (spec p e h t A).
Proof.
 pose proof (eq_subst G g h (spec (map (rn Datatypes.S) p) (shift_term e) (Var 0) (shift_term t) (shift_term A))) as move.
 unfold inst in move;rewrite !spec_sub,!instantiate_shift_term,!map_comp in move.
 assert (same:forall v,map (fun z=>sb (replace_zero v) (rn Datatypes.S z)) p=p).
 { intro v;rewrite <-(map_id p) at 2;apply map_ext,instantiate_shift_term. }
 rewrite !same in move;exact (move eq old).
Defined.

Definition restart G O P p K0 PS QS m tick n D u V0 q k C0 E t B e (model:derives G (K.conditions O))
 (captured:derives G (ArithmeticFusedCapturedMemory.origin_point O K0 PS QS m tick n D u V0 q k C0 E t B))
 (laws:cases G (remembered O P) p (budget O e)):derives G (spec p e (initial p) t B).
Proof.
 eapply change_grade;[apply arithmetic,addition_zero|].
 eapply (S.original_typing observation G (remembered O P) p Zero (budget O e) e k C0 t B);[exact model| |exact laws|].
 - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ captured)))).
 - apply ArithmeticFusedTerminalSourceRestart.unit_credit.
Defined.
End ArithmeticFusedPrepaidRows.
Print Assumptions ArithmeticFusedPrepaidRows.restart.
