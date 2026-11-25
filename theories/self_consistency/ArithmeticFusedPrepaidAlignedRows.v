(** A remembered row quantifies only over substitutions for its own
    original context. Its compact lookup and replacement witnesses have
    the destination typing already certified by the captured environment. *)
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
 ArithmeticFusedMemoryActivation ArithmeticFusedTerminalSourceRestart ArithmeticFusedCapturedMemory
 ArithmeticFusedCapturedPrefix ArithmeticFusedAtomicAppendBudget ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFamilyContext ArithmeticFusedClosureEnvironment ArithmeticJointEnvironment ArithmeticFusedPrepaidRows ArithmeticFusedPrepaidRowsLeaves
 ArithmeticFusedPrepaidRowsDispatch ArithmeticFusedPrepaidRowsLookup ArithmeticFusedStagedDispatch.
Module ArithmeticFusedPrepaidAlignedRows.
Import ArithmeticEquality.ArithmeticEquality ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module R:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module D:=ArithmeticFusedPrepaidRowsDispatch.ArithmeticFusedPrepaidRowsDispatch.
Module M:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Module K:=R.K. Module F:=R.F. Module S:=R.S. Module I:=R.I.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Local Abbreviation env:=J.environment. Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Definition payload:=(R.parameters*term)%type.
Definition map (f:term->term) (p:payload):payload:=(R.map f (fst p),f (snd p)).
Lemma map_ext p f h (eq:forall x,f x=h x):map f p=map h p.
Proof. destruct p;unfold map;f_equal;[apply R.map_ext|];apply eq. Qed.
Lemma map_comp p f h:map f (map h p)=map (fun x=>f (h x)) p.
Proof. unfold map;cbn [fst snd];rewrite R.map_comp;reflexivity. Qed.
Lemma map_id p:map (fun x=>x) p=p.
Proof. destruct p;unfold map;cbn;rewrite R.map_id;reflexivity. Qed.
Definition point O p k C e g t A n D0 E u V:=Imp
 (env O (R.worker (fst p)) (out (R.core (fst p))) (snd p) Zero k C n D0 E)
 (R.point (fst p) e g t A n D0 E u V).
Definition spec O p k C e g t A:=alls 5 (R.limit (fst p))
 (point (K.up_parameters 5 O) (map (rn (fun i=>5+i)) p) (up 5 k) (up 5 C)
   (up 5 e) (up 5 g) (up 5 t) (up 5 A) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_ren O p k C e g t A n D0 E u V f:rename_formula f (point O p k C e g t A n D0 E u V)=
 point (K.rename_parameters f O) (map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f g)
 (rn f t) (rn f A) (rn f n) (rn f D0) (rn f E) (rn f u) (rn f V).
Proof. unfold point;cbn [rename_formula];rewrite J.environment_rename,R.point_ren;reflexivity. Qed.
Lemma point_sub O p k C e g t A n D0 E u V f:subst_formula f (point O p k C e g t A n D0 E u V)=
 point (K.subst_parameters f O) (map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f g)
 (sb f t) (sb f A) (sb f n) (sb f D0) (sb f E) (sb f u) (sb f V).
Proof. unfold point;cbn [subst_formula];rewrite J.environment_subst,R.point_sub;reflexivity. Qed.
Lemma spec_ren O p k C e g t A f:rename_formula f (spec O p k C e g t A)=
 spec (K.rename_parameters f O) (map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f g) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,K.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename,!map_comp;f_equal;f_equal;apply map_ext;intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma spec_sub O p k C e g t A f:subst_formula f (spec O p k C e g t A)=
 spec (K.subst_parameters f O) (map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f g) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,K.up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up,!map_comp;f_equal;f_equal;apply map_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma spec_bounded O p k C e g t A:bounded (spec O p k C e g t A).
Proof. apply alls_bounded,bounded_imp;[apply J.environment_bounded|].
 unfold R.point;repeat first [apply R.C.slots_bounded|apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|
 apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply R.V.validity_bounded|apply bounded_imp]. Qed.
Record family:=Family {original:K.parameters; data:payload; reach:term; extra:term}.
Definition action f z:=Family (K.map_parameters f (original z)) (map f (data z)) (f (reach z)) (f (extra z)).
Definition schema:I.signature.
Proof.
 refine {|I.schema_family:=family;I.schema_action:=action;I.schema_origin:=original;
 I.schema_spec:=fun z k C t A=>spec (original z) (data z) k C (reach z) (Add (R.initial (fst (data z))) (extra z)) t A|}.
 - intros p f h same;unfold action;f_equal;first [apply K.map_parameters_ext|apply map_ext|idtac];apply same.
 - intros p f h;unfold action;cbn [original data reach extra];rewrite K.map_parameters_compose,map_comp;reflexivity.
 - intros [o p e g];unfold action;cbn [original data reach extra];rewrite K.map_parameters_identity,map_id;reflexivity.
 - reflexivity.
 - intros;apply spec_bounded.
 - intros;apply spec_ren.
 - intros;apply spec_sub.
Defined.
Definition observation:S.observation.
Proof. refine {|S.payload:=payload;S.move:=map;S.move_ext:=map_ext;S.move_comp:=map_comp;S.move_id:=map_id;
 S.result_schema:=schema;S.at_grade:=fun F0 p r=>Family (F.origin F0) p (F.reach F0) r|};reflexivity. Defined.
Definition aligned G O p k C e g t A (h:derives G (R.spec (fst p) e g t A)):derives G (spec O p k C e g t A).
Proof. unfold spec;apply introduce,imp_intro,under;exact (fresh 5 _ G _ h). Defined.
Definition methods:M.source_methods observation.
Proof.
 refine (M.SourceMethods observation (fun G P p=>D.ready G P (fst p))
 (fun G P p=>D.original_model G P (fst p)) (fun G H f P p mv=>D.carry G H f P (fst p) mv) _ _).
 - intros G P p e r;destruct r;constructor;assumption.
 - intros G P p d k C kind a A r old;apply aligned;exact (D.leaf G P (fst p) d k C kind a A r old).
Defined.
Definition critical G P p e:=M.Source.critical observation methods G P p Zero (R.budget (F.origin P) e).
Definition typed G P p e k C t A (models:D.ready G P (fst p))
 (rules:critical G P p e) (old:derives G (ArithmeticTypedEnvironmentSyntax.typing (F.origin P) k C t A)):
 derives G (spec (F.origin P) p k C e (Add (R.initial (fst p)) Zero) t A).
Proof.
 eapply (M.Source.original_typing observation methods G P p Zero (R.budget (F.origin P) e) e k C t A);
 [exact models|exact rules|exact old|apply ArithmeticFusedTerminalSourceRestart.unit_credit].
Defined.
Definition use G O p k C e g t A n D E u B (h:derives G (spec O p k C e g t A))
 (aligned_env:derives G (env O (R.worker (fst p)) (out (R.core (fst p))) (snd p) Zero k C n D E))
 (slots:derives G (R.C.slots (R.worker (fst p)) (out (R.core (fst p))) (R.world (fst p) e) (R.seed (fst p)) g n D E))
 (subj:derives G (ArithmeticTypedEnvironmentSyntax.replaced (R.worker (fst p)) Zero n E t u))
 (class:derives G (ArithmeticTypedEnvironmentSyntax.replaced (R.worker (fst p)) Zero n E A B))
 (typed0:derives G (ArithmeticTypedEnvironmentSyntax.typing (out (R.core (fst p))) n D u B)):
 derives G (R.V.validity (R.world (fst p) e) (R.seed (fst p)) g (ArithmeticFusedInsertionPaths.node Zero n D u B)).
Proof.
 pose (a:=fun i=>match i with 0=>B|1=>u|2=>E|3=>D|_=>n end).
 assert (fit:forall i,i<5->derives G (Le (a i) (R.limit (fst p)))).
 { intros [|[|[|[|[|i]]]]] hi;cbn [a];try lia;unfold R.limit,R.C.box.
   all: eapply transitive;[apply ArithmeticDiscreteOrder.reflects|].
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 3 typed0).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 2 typed0).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;n;E;t;u] 2 subj).
   - apply ArithmeticAdditionCancellation.extend_right.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 1 typed0).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 0 typed0).
   - apply ArithmeticDigitBounds.extend_left. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ a fit h) as take.
 rewrite point_sub,K.parameters_assign,map_comp,!ArithmeticLocalAssignments.assign_up in take.
 assert (same:map (fun x=>subst_term (ArithmeticLocalAssignments.assign 5 a) (up 5 x)) p=p).
 { rewrite <-(map_id p) at 2;apply map_ext,ArithmeticLocalAssignments.assign_up. }
 change (derives G (point O (map (fun x=>subst_term (ArithmeticLocalAssignments.assign 5 a) (up 5 x)) p) k C e g t A n D E u B)) in take.
 rewrite same in take.
 pose proof (imp_elim _ _ _ take aligned_env) as row.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ row slots) subj) class) typed0).
Defined.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Definition physical G O P0 PF s v w Z g e seed root price q k C env0 t A b rank y V
 (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (p:=R.Parameters (K0 s) (E.target s) root price seed g) (data0:payload:=(p,budget (E.bound s)))
 (models:D.ready G (R.remembered O PF) p) (rules:critical G (R.remembered O PF) data0 e)
 (old:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A))
 (charged:derives G (ArithmeticFusedClosureEnvironment.enveloped O P0 (ArithmeticFusedCapturedPrefix.target s v)
    (K0 s) (E.bound s) q k C (E.depth v) (E.context v) env0))
 (slots:derives G (R.C.slots (K0 s) (E.interpretation s) (R.world p e) seed g (E.depth v) (E.context v) env0))
 (actual:derives G (ArithmeticFusedCapturedMemory.answer_point O (K0 s) (E.interpretation s)
   P0 (ArithmeticFusedCapturedPrefix.target s v) (E.bound s) q (E.tick v) k C (E.depth v) (E.context v) env0 t A b rank y V)):
 derives G (R.V.validity (R.world p e) seed g (ArithmeticFusedInsertionPaths.node Zero (E.depth v) (E.context v) y V)).
Proof.
 pose proof (typed G (R.remembered O PF) data0 e k C t A models rules old) as ih.
 assert (eq:derives G (Eq (Add g Zero) g)) by (apply arithmetic,addition_zero).
 pose proof (eq_subst G (Add g Zero) g
   (spec (K.rename_parameters Datatypes.S O) (map (rn Datatypes.S) data0) (shift_term k) (shift_term C)
      (shift_term e) (Var 0) (shift_term t) (shift_term A))) as change.
 unfold inst in change;rewrite !spec_sub,!K.parameters_inst,!instantiate_shift_term,!map_comp in change.
 assert (same:forall v0,map (fun x=>sb (replace_zero v0) (rn Datatypes.S x)) data0=data0).
 { intro v0;rewrite <-(map_id data0) at 2;apply map_ext,instantiate_shift_term. }
 rewrite !same in change.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ actual))) as result.
 eapply (use _ O data0 k C e g t A (E.depth v) (E.context v) env0);[exact (change eq ih)|
   exact (ArithmeticFusedPrepaidRowsLookup.physical_joint G O P0 s v w Z ready q k C env0 charged)|
   exact slots|exact (and_left _ _ _ result)|exact (and_left _ _ _ (and_right _ _ _ result))|
   exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ result)))].
Defined.
End ArithmeticFusedPrepaidAlignedRows.
Print Assumptions ArithmeticFusedPrepaidAlignedRows.typed.
Print Assumptions ArithmeticFusedPrepaidAlignedRows.physical.
