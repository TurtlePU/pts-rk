(** The actual subject/classifier path projects to a path from the
    same classifier to its unchanged sort, at every original cutoff.
    Normality and the source code price are carried along that path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionAssociativity ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths
 ArithmeticFusedVertexInduction ArithmeticFormulaSubstitution ArithmeticFusedGradedLookup ArithmeticFusedPathClosure ArithmeticFusedPathAnnotation ArithmeticFusedJointPathLambda ArithmeticFusedJointPathTransport
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow
 ArithmeticFusedAnnotationEdge ArithmeticFusedFutureGuardedQuotation ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices.
Module ArithmeticFusedJointPathClassifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module K:=ArithmeticFusedVertexInduction.ArithmeticFusedVertexInduction.
Module S0:=ArithmeticFusedJointPathTransport.ArithmeticFusedJointPathTransport.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation lam:=(binary StructuralCodes.TLam).
Local Abbreviation pi:=(binary StructuralCodes.TPi).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation core p:=(W.core (T.world p)).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let J:=constr:(and_right _ _ _ H0) in field J].

Local Abbreviation ctx p n D:=(fact (Q.scope_table (core p)) (Succ (Q.scope_bound (core p))) Context [n;D]).
Definition value p base a n D B:=And (Eq n (Add base a))
 (And (ctx p n D) (And (A.state (core p) (T.width0 p) (T.nodes p) (T.nt p) (T.supp p) (T.st p) n B)
 (P.path (T.world p) (T.seed p) (T.grade p) (T.ann p) (node a n D B (sort (T.rank p)))))).
Definition resources p i:=And (A.models (core p) (T.width0 p) (T.nodes p) (T.nt p) (T.supp p) (T.st p))
 (And (fact (Q.src_original (core p)) (Succ (Q.src_bound (core p))) Natural [T.rank p;i])
 (Le (sort (T.rank p)) (Q.src_bound (core p)))).
Lemma resources_ren p i f:rename_formula f (resources p i)=resources (T.ren f p) (rn f i).
Proof. unfold resources;cbn [rename_formula];rewrite A.models_ren,fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma value_ren p base a n D B f:rename_formula f (value p base a n D B)=
 value (T.ren f p) (rn f base) (rn f a) (rn f n) (rn f D) (rn f B).
Proof. unfold value;cbn [rename_formula];rewrite fact_rename,A.state_ren,P.path_ren,H.node_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma value_sub p base a n D B f:subst_formula f (value p base a n D B)=
 value (T.sub f p) (sb f base) (sb f a) (sb f n) (sb f D) (sb f B).
Proof. unfold value;cbn [subst_formula];rewrite fact_subst,A.state_sub,P.path_sub,H.node_sub,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma value_bounded p base a n D B:bounded (value p base a n D B).
Proof. unfold value;repeat first [apply A.state_bounded|apply P.path_bounded|apply fact_bounded|apply bounded_and|apply bounded_eq]. Qed.
Definition matrix p base:=value (S0.lift 5 p) (up 5 base) (Var 4) (Var 3) (Var 2) (Var 0).
Lemma matrix_ren p base f a n D t B:K.value (matrix p base) (fun i=>Var (f i)) a n D t B=
 value (T.ren f p) (rn f base) a n D B.
Proof. rewrite K.eval_renaming;unfold matrix;rewrite value_ren,S0.lift_ren,ArithmeticBoundedClauseSyntax.up_rename,
 value_sub,S0.assigned,ArithmeticLocalAssignments.assign_up;reflexivity. Qed.
Lemma matrix_init p base a n D t B:K.value (matrix p base) Var a n D t B=value p base a n D B.
Proof. rewrite K.eval_initial;unfold matrix;rewrite value_sub,S0.assigned,ArithmeticLocalAssignments.assign_up;reflexivity. Qed.

Definition step G s v w Z (ready:R.ready G s v w Z) root reach g N Y V H0 r i start base
 (p:=T.physical s root reach g N Y V H0 r start Zero)
 (aux:derives G (resources p i)) (room:derives G (Le (Add base reach) (bound s)))
 a n D t B d I k X u B' (prior:derives G (value p base a n D B))
 (req:derives G (S0.query p n D t B d I k X u B')) (charge:derives G (Le (Add a d) reach)):
 derives G (value p base (Add a d) (Add n d) X B').
Proof.
 assert (eq:derives G (Eq (Add n d) (Add base (Add a d)))).
 { eapply ArithmeticEquality.transitivity;[apply addition;[field prior|apply eq_reflexivity]|
    apply ArithmeticAdditionAssociativity.associative]. }
 assert (depth:derives G (Le (Add n d) (bound s))).
 { eapply left_equality;[apply symmetry;exact eq|]. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact room]. }
 pose proof (and_left _ _ _ req) as scoped. pose proof (and_left _ _ _ scoped) as ask.
 pose proof (and_right _ _ _ scoped) as lookups. pose proof (and_left _ _ _ ask) as edge.
 apply and_intro;[exact eq|apply and_intro;[field lookups|apply and_intro]].
 - eapply (A.physical_after G s v w Z ready root reach N Y V H0 n D d I k X B B');[exact edge|field aux|field prior|field ask|exact depth].
 - eapply ArithmeticFusedPathClosure.compose;[field prior|].
   eapply (P.edge G (T.world p) (T.seed p) g a n D B (sort r) d I k X B' (sort r));[exact charge|].
   apply and_intro;[apply and_intro;[|exact lookups]|exact (and_right _ _ _ req)].
   eapply (ArithmeticFusedAnnotationEdge.request G (T.world p) n D d I k X B B' r i);
   [exact (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started))|exact edge|field prior|field aux|field aux|field ask].
Defined.

Definition on_path G s v w Z (ready:R.ready G s v w Z) root reach g N Y V H0 r i base D t B a n X u C
 (start:=node Zero base D B (sort r)) (p:=T.physical s root reach g N Y V H0 r start Zero)
 (aux:derives G (resources p i)) (room:derives G (Le (Add base reach) (bound s)))
 (source:derives G (ctx p base D)) (initial:derives G (A.state (target s) (bound s) N Y V H0 base B))
 (fit:derives G (Le start (ArithmeticFusedInsertionPaths.limit (T.world p))))
 (path:derives G (P.path (T.world p) (T.seed p) g (node Zero base D t B) (node a n X u C))):
 derives G (value p base a n X C).
Proof.
 rewrite <-(matrix_init p base a n X u C).
 eapply (K.on_path G (T.world p) (T.seed p) g (matrix p base) Zero base D t B).
 - apply value_bounded.
 - rewrite matrix_init;apply and_intro;[apply symmetry,arithmetic,addition_zero|apply and_intro;[exact source|apply and_intro;[exact initial|]]].
   apply ArithmeticFusedPathClosure.identity,fit.
 - exact path.
 - intros J f mv a0 n0 D0 t0 A0 d I k Y0 y B0 paid req prev.
   rewrite matrix_ren in prev|-*. unfold p in prev|-*;rewrite T.physical_ren in prev|-*.
   pose proof (mv _ aux) as ax;rewrite resources_ren in ax;unfold p in ax;rewrite T.physical_ren in ax.
   change (derives J (S0.query (T.ren f p) n0 D0 t0 A0 d I k Y0 y B0)) in req.
   unfold p in req;rewrite T.physical_ren in req.
   exact (step J (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (R.transport G J f s v w Z mv ready)
     (rn f root) (rn f reach) (rn f g) (rn f N) (rn f Y) (rn f V) (rn f H0) (rn f r) (rn f i)
     (rn f start) (rn f base) ax (mv _ room) a0 n0 D0 t0 A0 d I k Y0 y B0 prev req paid).
Defined.
End ArithmeticFusedJointPathClassifier.
Print Assumptions ArithmeticFusedJointPathClassifier.on_path.
