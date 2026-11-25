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
 ArithmeticFusedJointPathTerminal ArithmeticFusedPathAnnotation ArithmeticFusedJointPathAbstraction ArithmeticFusedIndexedProductValidity ArithmeticFusedIndexedProductPath ArithmeticTypingOffsetSetup ArithmeticFusedFramedLambdaPath ArithmeticFusedFramedClassifier.
Module ArithmeticFusedFramedLambdaValidity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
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
Local Abbreviation ctx p n D:=(fact (ArithmeticTypingOffsetParameters.scope_table (ArithmeticFusedFutureGuardedWorld.core (world p))) (Succ (ArithmeticTypingOffsetParameters.scope_bound (ArithmeticFusedFutureGuardedWorld.core (world p)))) Context [n;D]).
Local Abbreviation normal_state p:= (ArithmeticFusedPathAnnotation.state (ArithmeticFusedFutureGuardedWorld.core (world p)) (ArithmeticFusedJointPathLambda.width0 p)
 (ArithmeticFusedJointPathLambda.nodes p) (ArithmeticFusedJointPathLambda.nt p)
 (ArithmeticFusedJointPathLambda.supp p) (ArithmeticFusedJointPathLambda.st p)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h) in field h'].

Import ArithmeticFusedJointPathAbstraction.ArithmeticFusedJointPathAbstraction.
Local Abbreviation childctx h:=(ext (domain0 h) (declaration h)).
Definition parent P w seed0 h:=ArithmeticFusedJointPathLambda.Parameters P w seed0 (level h)
 (ann_nodes h) (ann_node_table h) (ann_support h) (ann_support_table h) (rank h)
 (node Zero (base h) (domain0 h) (declaration h) (sort (rank h)))
 (node Zero (Succ (base h)) (childctx h) (subject h) (classifier0 h)).
Definition codomain P w seed0 h:=ArithmeticFusedJointPathLambda.Parameters P w seed0 (Succ (level h))
 (class_nodes h) (class_node_table h) (class_support h) (class_support_table h) (classifier_rank h)
 (node Zero (Succ (base h)) (childctx h) (classifier0 h) (sort (classifier_rank h))) Zero.
Lemma parent_ren P w seed0 h f:ArithmeticFusedJointPathLambda.ren f (parent P w seed0 h)=parent (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f seed0) (ArithmeticFusedJointPathAbstraction.ren f h).
Proof. unfold parent,ArithmeticFusedJointPathLambda.ren,ArithmeticFusedJointPathLambda.action;cbn [ArithmeticFusedJointPathLambda.world ArithmeticFusedJointPathLambda.width0 ArithmeticFusedJointPathLambda.seed ArithmeticFusedJointPathLambda.grade ArithmeticFusedJointPathLambda.nodes ArithmeticFusedJointPathLambda.nt ArithmeticFusedJointPathLambda.supp ArithmeticFusedJointPathLambda.st ArithmeticFusedJointPathLambda.rank ArithmeticFusedJointPathLambda.ann ArithmeticFusedJointPathLambda.child];rewrite !ArithmeticFusedScopedPaths.node_ren,
 ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma codomain_ren P w seed0 h f:ArithmeticFusedJointPathLambda.ren f (codomain P w seed0 h)=codomain (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f seed0) (ArithmeticFusedJointPathAbstraction.ren f h).
Proof. unfold codomain,ArithmeticFusedJointPathLambda.ren,ArithmeticFusedJointPathLambda.action;cbn [ArithmeticFusedJointPathLambda.world ArithmeticFusedJointPathLambda.width0 ArithmeticFusedJointPathLambda.seed ArithmeticFusedJointPathLambda.grade ArithmeticFusedJointPathLambda.nodes ArithmeticFusedJointPathLambda.nt ArithmeticFusedJointPathLambda.supp ArithmeticFusedJointPathLambda.st ArithmeticFusedJointPathLambda.rank ArithmeticFusedJointPathLambda.ann ArithmeticFusedJointPathLambda.child];rewrite ArithmeticFusedScopedPaths.node_ren,
 ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition inputs P w seed0 size h:=let p:=parent P w seed0 h in let pc:=codomain P w seed0 h in
 And (ArithmeticFusedFramedLambdaPath.inputs p size (index h)) (And (ArithmeticFusedFramedClassifier.inputs pc size (classifier_index h))
 (And (Le (Add (Succ (base h)) (ArithmeticFusedFutureGuardedWorld.reach P)) w) (And (Le (ArithmeticFusedIndexedProductValidity.fee (ArithmeticFusedFutureGuardedWorld.price P)) (ArithmeticTypingOffsetParameters.src_bound (ArithmeticFusedFutureGuardedWorld.core P)))
 (And (motive p (base h) Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h)))
 (And (ArithmeticFusedJointPathClassifier.value pc (Succ (base h)) Zero (Succ (base h)) (childctx h) (classifier0 h))
 (And (ArithmeticFusedResidualObservation.validity P seed0 (Succ (level h)) (ArithmeticFusedJointPathLambda.child p)) (ArithmeticFusedResidualObservation.validity P seed0 (Succ (level h)) (ArithmeticFusedJointPathLambda.ann pc)))))))).
Lemma inputs_ren P w seed0 size h f:rename_formula f (inputs P w seed0 size h)=
 inputs (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f seed0) (rn f size) (ArithmeticFusedJointPathAbstraction.ren f h).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedFramedLambdaPath.inputs_ren,ArithmeticFusedFramedClassifier.inputs_ren,ArithmeticFusedIndexedProductValidity.fee_ren,ArithmeticFusedJointPathTransport.motive_ren,ArithmeticFusedJointPathClassifier.value_ren,!ArithmeticFusedResidualObservation.validity_ren,
 !ArithmeticBinaryConstructors.binary_rename,parent_ren,codomain_ren;unfold parent,codomain;cbn [ArithmeticFusedJointPathLambda.child ArithmeticFusedJointPathLambda.ann];rewrite !ArithmeticFusedScopedPaths.node_ren,
 !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition finish G P w seed0 size h a n D x U b t B (p:=parent P w seed0 h) (pc:=codomain P w seed0 h)
 (all:derives G (inputs P w seed0 size h)) (bn:derives G (Le n w)) (part:derives G (ArithmeticFusedJointPathLambda.point p a n D x U b t B)):
 derives G (ArithmeticFusedResidualObservation.terminal P a n D x U).
Proof.
 pose proof (and_left _ _ _ all) as ann. pose proof (and_left _ _ _ (and_right _ _ _ all)) as cls.
 pose proof (and_right _ _ _ (and_right _ _ _ ann)) as money.
 pose proof (and_left _ _ _ (and_right _ _ _ ann)) as ra.
 pose proof (and_left _ _ _ (and_right _ _ _ cls)) as rc.
 pose proof (and_right _ _ _ (and_right _ _ _ part)) as par.
 pose proof (and_left _ _ _ par) as ast.
 pose proof (and_right _ _ _ (and_right _ _ _ par)) as states.
 pose proof (and_left _ _ _ states) as parent_state. pose proof (and_right _ _ _ states) as body.
 pose proof (ArithmeticFusedFramedClassifier.on_path G pc (Succ (base h)) size (classifier_index h) (childctx h) (subject h) (classifier0 h)
 a (Succ n) (ext D b) t B cls ltac:(field all) ltac:(field all) ltac:(field body)) as cv.
 assert (dn:derives G (Le n (ArithmeticFusedFutureGuardedWorld.price P))) by (eapply transitive;[exact bn|field money]).
 assert (da:derives G (Le b (ArithmeticFusedFutureGuardedWorld.price P))) by (eapply transitive;[field ast|field money]).
 eapply (ArithmeticFusedJointPathAbstraction.transport G P a n D b t B x U);[field part|field part|].
 eapply (ArithmeticFusedJointPathTerminal.from_quote G P a n D b t B (rank h) (index h) (classifier_rank h) (classifier_index h)).
 - field ann.
 - unfold ArithmeticFusedJointPathTerminal.facts.
   repeat first [exact dn|exact da|solve [field (and_right _ _ _ parent_state)]|solve [field (and_right _ _ _ (and_left _ _ _ body))]|
    solve [field ast]|solve [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cv)))]|solve [field ra]|solve [field rc]|
    solve [eapply ArithmeticFusedResidualObservation.observe;[field ra|field par]]|solve [eapply ArithmeticFusedResidualObservation.observe;[field all|field body]]|
    solve [eapply ArithmeticFusedResidualObservation.observe;[field all|field cv]]|apply and_intro].
   eapply (ArithmeticFusedResidualObservation.observe G P seed0 (Succ (level h)) (ArithmeticFusedJointPathLambda.ann pc));[field all|field cv].
 - eapply ArithmeticFusedIndexedProductValidity.quote;[field ann|field all|exact dn|exact da|field ast].
Defined.
Definition endpoint G P w seed0 size h a n D x U (p:=parent P w seed0 h)
 (all:derives G (inputs P w seed0 size h))
 (path:derives G (ArithmeticFusedGradedPaths.path P seed0 (level h)
 (node Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h))) (node a n D x U))):
 derives G (ArithmeticFusedResidualObservation.terminal P a n D x U).
Proof.
 assert (room:derives G (Le (Add (base h) (ArithmeticFusedFutureGuardedWorld.reach P)) w)).
 { eapply transitive;[apply successor_right,reflexive|]. eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|field all]. }
 pose proof (ArithmeticFusedFramedLambdaPath.on_path G p (base h) size (index h) Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h))
 a n D x U ltac:(field all) room ltac:(field all) path) as reached.
 pose proof (ArithmeticFusedJointPathAbstraction.spent G P seed0 (level h) Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h))
 a n D x U (zero _ _) path) as pay.
 assert (depth:derives G (Le n w)) by (eapply left_equality;[apply symmetry;field reached|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact pay|exact room]]).
 pose (f:=fun i:nat=>3+i). pose (cap:=ArithmeticTypingOffsetParameters.offset_bound (ArithmeticFusedFutureGuardedWorld.core P)).
 eapply (eliminate 3 cap);[|exact (and_right _ _ _ reached)]. unfold raise;rewrite ArithmeticFusedResidualObservation.terminal_ren.
 match goal with |- derives ?J _=>assert (mv:forall F0,derives G F0->derives J (rename_formula f F0))
 by (intros F0 hh;apply under;exact (push 3 cap G F0 hh)) end.
 pose proof (mv _ all) as ff;rewrite inputs_ren in ff.
 eapply (finish _ (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f seed0) (rn f size) (ArithmeticFusedJointPathAbstraction.ren f h) (rn f a) (rn f n) (rn f D) (rn f x) (rn f U)
 (Var 2) (Var 1) (Var 0));[exact ff|exact (mv _ depth)|rewrite <-parent_ren;apply here].
Defined.
Definition valid G P w seed0 size h (all:derives G (inputs P w seed0 size h)):
 derives G (ArithmeticFusedResidualObservation.validity P seed0 (level h) (node Zero (base h) (domain0 h) (lam (declaration h) (subject h)) (pi (declaration h) (classifier0 h)))).
Proof.
 pose (f:=fun i:nat=>5+i). pose (cap:=limit P). apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |- derives (?F0::?J) _=>assert (mv:forall F,derives G F->derives (F0::J) (rename_formula f F))
 by (intros F hh;apply under;exact (push 5 cap G F hh));pose proof (here J F0) as trail end.
 pose proof (mv _ all) as ff;rewrite inputs_ren in ff. unfold up in trail;rewrite ArithmeticFusedScopedPaths.node_ren,!ArithmeticBinaryConstructors.binary_rename in trail.
 eapply (endpoint _ (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f seed0) (rn f size) (ArithmeticFusedJointPathAbstraction.ren f h));[exact ff|exact trail].
Defined.
End ArithmeticFusedFramedLambdaValidity.
Print Assumptions ArithmeticFusedFramedLambdaValidity.valid.
