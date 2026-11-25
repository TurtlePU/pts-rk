(** Residual validity of a lambda from the actual annotation, body and
    codomain premises. The body and classifier use the same extended
    context at each reached vertex, including the final observation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths
 ArithmeticFusedVertexInduction ArithmeticFusedPathClosure ArithmeticFusedResidualObservation
 ArithmeticFusedJointPathLambda ArithmeticFusedJointPathClassifier ArithmeticFusedJointPathTransport
 ArithmeticFusedJointPathTerminal ArithmeticFusedPathAnnotation.
Module ArithmeticFusedJointPathAbstraction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation lam:=(binary StructuralCodes.TLam).
Local Abbreviation pi:=(binary StructuralCodes.TPi).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Local Abbreviation rn:=rename_term.
Local Abbreviation world:=ArithmeticFusedJointPathLambda.world.
Local Abbreviation seed:=ArithmeticFusedJointPathLambda.seed.
Local Abbreviation grade:=ArithmeticFusedJointPathLambda.grade.
Local Abbreviation root_ann:=ArithmeticFusedJointPathLambda.ann.
Local Abbreviation root_body:=ArithmeticFusedJointPathLambda.child.
Local Abbreviation point:=ArithmeticFusedJointPathLambda.point.
Local Abbreviation vertex:=ArithmeticFusedJointPathLambda.vertex.
Local Abbreviation motive:=ArithmeticFusedJointPathTransport.motive.
Local Abbreviation value:=ArithmeticFusedJointPathLambda.value.
Local Abbreviation ctx p n D:=(fact (Q.scope_table (W.core (world p))) (Succ (Q.scope_bound (W.core (world p)))) Context [n;D]).
Local Abbreviation normal_state p:= (A.state (W.core (world p)) (ArithmeticFusedJointPathLambda.width0 p)
 (ArithmeticFusedJointPathLambda.nodes p) (ArithmeticFusedJointPathLambda.nt p)
 (ArithmeticFusedJointPathLambda.supp p) (ArithmeticFusedJointPathLambda.st p)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h) in field h'].

Definition payload p pc base D b t B i j:=And (ArithmeticFusedJointPathLambda.resources p i)
 (And (ArithmeticFusedJointPathClassifier.resources pc j)
 (And (motive p base Zero base D (lam b t) (pi b B))
 (And (ctx pc (Succ base) (ext D b)) (And (normal_state pc (Succ base) B)
 (And (Le (root_ann pc) (limit (world pc))) (And (O.validity (world p) (seed p) (Succ (grade p)) (root_body p))
 (O.validity (world pc) (seed pc) (grade pc) (root_ann pc)))))))).
Lemma payload_ren p pc base D b t B i j f:rename_formula f (payload p pc base D b t B i j)=
 payload (ArithmeticFusedJointPathLambda.ren f p) (ArithmeticFusedJointPathLambda.ren f pc)
  (rn f base) (rn f D) (rn f b) (rn f t) (rn f B) (rn f i) (rn f j).
Proof. unfold payload;cbn [rename_formula];rewrite ArithmeticFusedJointPathLambda.resources_ren,
 ArithmeticFusedJointPathClassifier.resources_ren,ArithmeticFusedJointPathTransport.motive_ren,
 fact_rename,A.state_ren,!O.validity_ren;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,
 ArithmeticFusedScopedPaths.limit_ren;reflexivity. Qed.

Record binder:=Binder { cutoff_root:term; reach:term; level:term; base:term; domain0:term;
 declaration:term; subject:term; classifier0:term; rank:term; index:term; classifier_rank:term; classifier_index:term;
 ann_nodes:term; ann_node_table:term; ann_support:term; ann_support_table:term;
 class_nodes:term; class_node_table:term; class_support:term; class_support_table:term }.
Definition ren f h:=Binder (rn f (cutoff_root h)) (rn f (reach h)) (rn f (level h)) (rn f (base h)) (rn f (domain0 h))
 (rn f (declaration h)) (rn f (subject h)) (rn f (classifier0 h)) (rn f (rank h)) (rn f (index h))
 (rn f (classifier_rank h)) (rn f (classifier_index h)) (rn f (ann_nodes h)) (rn f (ann_node_table h))
 (rn f (ann_support h)) (rn f (ann_support_table h)) (rn f (class_nodes h)) (rn f (class_node_table h))
 (rn f (class_support h)) (rn f (class_support_table h)).
Local Abbreviation extension h:=(ext (domain0 h) (declaration h)).
Definition parent s h:=ArithmeticFusedJointPathLambda.physical s (cutoff_root h) (reach h) (level h)
 (ann_nodes h) (ann_node_table h) (ann_support h) (ann_support_table h) (rank h)
 (node Zero (base h) (domain0 h) (declaration h) (sort (rank h)))
 (node Zero (Succ (base h)) (extension h) (subject h) (classifier0 h)).
Definition codomain s h:=ArithmeticFusedJointPathLambda.physical s (cutoff_root h) (reach h) (Succ (level h))
 (class_nodes h) (class_node_table h) (class_support h) (class_support_table h) (classifier_rank h)
 (node Zero (Succ (base h)) (extension h) (classifier0 h) (sort (classifier_rank h))) Zero.
Lemma parent_ren s h f:ArithmeticFusedJointPathLambda.ren f (parent s h)=parent (move_setup f s) (ren f h).
Proof. unfold parent;rewrite ArithmeticFusedJointPathLambda.physical_ren,!ArithmeticFusedScopedPaths.node_ren,
 ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma codomain_ren s h f:ArithmeticFusedJointPathLambda.ren f (codomain s h)=codomain (move_setup f s) (ren f h).
Proof. unfold codomain;rewrite ArithmeticFusedJointPathLambda.physical_ren,ArithmeticFusedScopedPaths.node_ren,
 ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition inputs s h:=And (Le (reach h) (duration s)) (And (Le (Succ (level h)) (Add (bound s) (duration s)))
 (And (Le (Add (Succ (base h)) (reach h)) (bound s))
 (payload (parent s h) (codomain s h) (base h) (domain0 h) (declaration h) (subject h) (classifier0 h) (index h) (classifier_index h)))).
Lemma inputs_ren s h f:rename_formula f (inputs s h)=inputs (move_setup f s) (ren f h).
Proof. unfold inputs;cbn [rename_formula];rewrite payload_ren,parent_ren,codomain_ren;reflexivity. Qed.

Definition transport G p a n D b t B x U
 (ex:derives G (Eq x (lam b t))) (eu:derives G (Eq U (pi b B)))
 (h:derives G (O.terminal p a n D (lam b t) (pi b B))):derives G (O.terminal p a n D x U).
Proof.
 pose proof (eq_subst G (lam b t) x (O.terminal (W.ren S p) (shift_term a) (shift_term n) (shift_term D)
   (Var 0) (shift_term (pi b B))) (symmetry _ _ _ ex)) as move_x.
 pose proof (eq_subst G (pi b B) U (O.terminal (W.ren S p) (shift_term a) (shift_term n) (shift_term D)
   (shift_term x) (Var 0)) (symmetry _ _ _ eu)) as move_U.
 unfold inst in move_x,move_U;rewrite !O.terminal_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in move_x,move_U.
 exact (move_U (move_x h)).
Defined.

Definition spent G p seed0 g a n D t B a' n' D' t' B'
 (start:derives G (Le a (W.reach p))) (path:derives G (ArithmeticFusedGradedPaths.path p seed0 g
 (node a n D t B) (node a' n' D' t' B'))):derives G (Le a' (W.reach p)).
Proof.
 pose (matrix:=Le (Var 4) (up 5 (W.reach p))).
 assert (special:forall f a0 n0 D0 t0 B0,
  ArithmeticFusedVertexInduction.value matrix (fun i=>Var (f i)) a0 n0 D0 t0 B0=Le a0 (rn f (W.reach p))).
 { intros;unfold matrix,ArithmeticFusedVertexInduction.value;cbn [subst_formula];
   rewrite ArithmeticFusedVertexInduction.bindings_ren_up;reflexivity. }
 assert (initial:forall a0 n0 D0 t0 B0,
  ArithmeticFusedVertexInduction.value matrix Var a0 n0 D0 t0 B0=Le a0 (W.reach p)).
 { intros;rewrite ArithmeticFusedVertexInduction.eval_initial;unfold matrix;cbn [subst_formula];rewrite ArithmeticLocalAssignments.assign_up;reflexivity. }
 rewrite <-(initial a' n' D' t' B');eapply (ArithmeticFusedVertexInduction.on_path G p seed0 g matrix a n D t B);
 [constructor|rewrite initial;exact start|exact path|].
 intros J f mv a0 n0 D0 t0 B0 d I k X u B1 charge req earlier;rewrite special;exact charge.
Defined.

Definition finish_vertex G s v w Z (ready:R.ready G s v w Z) h a n D x U b t B
 (facts:derives G (inputs s h)) (depth:derives G (Le n (bound s)))
 (part:derives G (point (parent s h) a n D x U b t B)):
 derives G (O.terminal (world (parent s h)) a n D x U).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ facts))) as pl.
 pose proof (and_right _ _ _ (and_right _ _ _ part)) as actual.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ actual))) as body.
 pose proof (ArithmeticFusedJointPathClassifier.on_path G s v w Z ready (cutoff_root h) (reach h) (Succ (level h))
   (class_nodes h) (class_node_table h) (class_support h) (class_support_table h) (classifier_rank h) (classifier_index h)
   (Succ (base h)) (extension h) (subject h) (classifier0 h) a (Succ n) (ext D b) t B
   ltac:(field pl) ltac:(field facts) ltac:(field pl) ltac:(field pl) ltac:(field pl) ltac:(field body)) as code.
 eapply (transport G (world (parent s h)) a n D b t B x U);[field part|field part|].
 eapply (ArithmeticFusedJointPathTerminal.reached G s v w Z ready (cutoff_root h) (reach h) (level h)
  (ann_nodes h) (ann_node_table h) (ann_support h) (ann_support_table h) (rank h) (index h)
  (root_ann (parent s h)) (root_body (parent s h)) (class_nodes h) (class_node_table h)
  (class_support h) (class_support_table h) (classifier_rank h) (classifier_index h)
  (root_ann (codomain s h)) (Succ (base h)) a n D b t B);[exact actual|exact code|
  field (and_left _ _ _ pl)|field pl|field pl|field (and_left _ _ _ pl)|field (and_left _ _ _ (and_right _ _ _ pl))|
  field (and_left _ _ _ pl)|field (and_left _ _ _ (and_right _ _ _ pl))|exact depth].
Defined.

Definition at_endpoint G s v w Z (ready:R.ready G s v w Z) h a n D x U
 (facts:derives G (inputs s h))
 (path:derives G (ArithmeticFusedGradedPaths.path (world (parent s h)) (seed (parent s h)) (level h)
 (node Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h)))
 (node a n D x U))):derives G (O.terminal (world (parent s h)) a n D x U).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ facts))) as pl.
 assert (room:derives G (Le (Add (base h) (reach h)) (bound s))).
 { eapply transitive;[apply successor_right,reflexive|].
   eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|field facts]. }
 pose proof (ArithmeticFusedJointPathTransport.on_path G s v w Z (cutoff_root h) (reach h) (level h)
  (ann_nodes h) (ann_node_table h) (ann_support h) (ann_support_table h) (rank h) (index h)
  (root_ann (parent s h)) (root_body (parent s h)) ready ltac:(field facts) ltac:(field facts) ltac:(field pl)
  (base h) room Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h))
  a n D x U ltac:(field pl) path) as reached.
 pose proof (spent G (world (parent s h)) (seed (parent s h)) (level h) Zero (base h) (domain0 h)
  (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h)) a n D x U (zero _ _) path) as pay.
 assert (depth:derives G (Le n (bound s))).
 { eapply left_equality;[apply symmetry;exact (and_left _ _ _ reached)|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact pay|exact room]. }
 pose (p:=parent s h). pose (f:=fun i:nat=>3+i).
 pose (cap:=Q.offset_bound (W.core (world p))).
 eapply (eliminate 3 cap);[|exact (and_right _ _ _ reached)]. unfold raise;rewrite O.terminal_ren.
 match goal with |- derives ?J _=>assert (mv:forall F0,derives G F0->derives J (rename_formula f F0))
 by (intros F0 hh;apply under;exact (push 3 cap G F0 hh)) end.
 pose proof (mv _ facts) as ff;rewrite inputs_ren in ff.
 match goal with |- derives (?q::?J) _=>pose proof (here J q) as prev end.
 match type of prev with derives ?J _=>change (derives J (point (ArithmeticFusedJointPathLambda.ren f (parent s h))
   (rn f a) (rn f n) (rn f D) (rn f x) (rn f U) (Var 2) (Var 1) (Var 0))) in prev end.
 rewrite parent_ren in prev.
 change (W.ren (fun i=>3+i) (world (parent s h))) with (world (ArithmeticFusedJointPathLambda.ren f (parent s h))).
 rewrite parent_ren.
 exact (finish_vertex _ (move_setup f s) (move_frame f v) (rn f w) (rn f Z)
 (R.transport G _ f s v w Z mv ready) (ren f h) (rn f a) (rn f n) (rn f D) (rn f x) (rn f U)
 (Var 2) (Var 1) (Var 0) ff (mv _ depth) prev).
Defined.

Definition valid G s v w Z (ready:R.ready G s v w Z) h (facts:derives G (inputs s h)):
 derives G (O.validity (world (parent s h)) (seed (parent s h)) (level h)
 (node Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h)))).
Proof.
 pose (p:=parent s h). pose (f:=fun i:nat=>5+i). pose (cap:=limit (world p)).
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |- derives ?J _=>assert (mv:forall F0,derives G F0->derives J (rename_formula f F0))
 by (intros F0 hh;apply under;exact (push 5 cap G F0 hh)) end.
 pose proof (mv _ facts) as ff;rewrite inputs_ren in ff.
 pose proof (parent_ren s h f) as eqp.
 match goal with |- derives (?q::?J) _=>pose proof (here J q) as path end.
 unfold up in path;rewrite ArithmeticFusedScopedPaths.node_ren,!ArithmeticBinaryConstructors.binary_rename in path.
 pose (s':=move_setup f s);pose (h':=ren f h).
 match type of path with derives ?J _=>
 assert (path':derives J (ArithmeticFusedGradedPaths.path (world (parent s' h')) (seed (parent s' h')) (level h')
 (node Zero (base h') (domain0 h') (lam (declaration h') (subject h')) (pi (declaration h') (classifier0 h')))
 (node (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))) by
    (unfold s',h';rewrite <-eqp;exact path) end.
 pose proof (at_endpoint _ s' (move_frame f v) (rn f w) (rn f Z) (R.transport G _ f s v w Z mv ready)
 h' (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) ff path') as done.
 unfold s',h' in done;rewrite <-eqp in done;exact done.
Defined.
End ArithmeticFusedJointPathAbstraction.
Print Assumptions ArithmeticFusedJointPathAbstraction.valid.
