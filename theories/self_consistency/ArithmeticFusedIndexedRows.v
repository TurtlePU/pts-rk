(** Original rows carry validity for their own declaration lookups.  The
    standing window pays for one fresh shift per remaining source binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent ArithmeticJointEnvironment ArithmeticFusedGradedLookup
 ArithmeticFusedFutureEntry ArithmeticFusedPrepaidRows ArithmeticFusedIndexedSlots.
Module ArithmeticFusedIndexedRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module R:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module K:=R.K. Module T:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Definition box p:=Add (R.Q.amount (R.core p)) (R.limit p).
Definition top O p:=Add (R.initial p) (T.carrier O).
Definition point O p k C e d t A h n D E u B:=
 Imp (Le d (T.carrier O)) (Imp (Le (Add (T.carrier O) e) (Add d h)) (Imp (Le h (R.Q.amount (R.core p)))
 (Imp (L.state (R.core p) (R.seed p) (Add (R.initial p) d) n D)
 (Imp (J.environment O (R.worker p) (out (R.core p)) (K.worker_bound (R.worker p)) Zero k C n D E)
 (Imp (X.slots O (R.worker p) (R.world p h) (R.seed p) (top O p) k C n D E)
 (Imp (run (R.worker p) Zero n E t u) (Imp (run (R.worker p) Zero n E A B)
 (Imp (ty (out (R.core p)) n D u B) (X.result (R.world p e) (R.seed p) (Add (R.initial p) d) n D u B))))))))).
Definition spec O p k C e d t A:=alls 6 (box p)
 (point (K.up_parameters 6 O) (R.map (rn (fun i=>6+i)) p) (up 6 k) (up 6 C) (up 6 e) (up 6 d)
   (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_ren O p k C e d t A h n D E u B f:rename_formula f (point O p k C e d t A h n D E u B)=
 point (K.rename_parameters f O) (R.map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f d)
 (rn f t) (rn f A) (rn f h) (rn f n) (rn f D) (rn f E) (rn f u) (rn f B).
Proof. unfold point;cbn [rename_formula];rewrite L.state_ren,J.environment_rename,X.slots_ren,
 !ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,X.result_ren;reflexivity. Qed.
Lemma point_sub O p k C e d t A h n D E u B f:subst_formula f (point O p k C e d t A h n D E u B)=
 point (K.subst_parameters f O) (R.map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f d)
 (sb f t) (sb f A) (sb f h) (sb f n) (sb f D) (sb f E) (sb f u) (sb f B).
Proof. unfold point;cbn [subst_formula];rewrite L.state_sub,J.environment_subst,X.slots_sub,
 !ArithmeticTypedEnvironmentSyntax.replaced_subst,ArithmeticTypedEnvironmentSyntax.typing_subst,X.result_sub;reflexivity. Qed.
Lemma spec_ren O p k C e d t A f:rename_formula f (spec O p k C e d t A)=
 spec (K.rename_parameters f O) (R.map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,K.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename,!R.map_comp;f_equal;f_equal;apply R.map_ext;intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma spec_sub O p k C e d t A f:subst_formula f (spec O p k C e d t A)=
 spec (K.subst_parameters f O) (R.map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f d) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,K.up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up,!R.map_comp;f_equal;f_equal;apply R.map_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma spec_bounded O p k C e d t A:bounded (spec O p k C e d t A).
Proof. apply alls_bounded;unfold point,X.result;repeat first [apply L.state_bounded|apply J.environment_bounded|
 apply X.slots_bounded|apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply R.V.validity_bounded|apply bounded_imp|constructor]. Qed.

Definition schema:R.I.signature.
Proof.
 refine {|R.I.schema_family:=R.family;R.I.schema_action:=R.action;R.I.schema_origin:=R.original;
 R.I.schema_spec:=fun z k C t A=>spec (R.original z) (R.data z) k C (R.reach z) (R.extra z) t A|}.
 - intros p f h same;unfold R.action;f_equal;first [apply K.map_parameters_ext|apply R.map_ext|idtac];apply same.
 - intros p f h;unfold R.action;cbn [R.original R.data R.reach R.extra];rewrite K.map_parameters_compose,R.map_comp;reflexivity.
 - intros [o p e g];unfold R.action;cbn [R.original R.data R.reach R.extra];rewrite K.map_parameters_identity,R.map_id;reflexivity.
 - reflexivity.
 - intros;apply spec_bounded.
 - intros;apply spec_ren.
 - intros;apply spec_sub.
Defined.
Definition observation:R.S.observation.
Proof. refine {|R.S.payload:=R.parameters;R.S.move:=R.map;R.S.move_ext:=R.map_ext;R.S.move_comp:=R.map_comp;R.S.move_id:=R.map_id;
 R.S.result_schema:=schema;R.S.at_grade:=fun P p d=>R.Family (R.F.origin P) p (R.F.reach P) d|};reflexivity. Defined.
End ArithmeticFusedIndexedRows.
Print Assumptions ArithmeticFusedIndexedRows.schema.
