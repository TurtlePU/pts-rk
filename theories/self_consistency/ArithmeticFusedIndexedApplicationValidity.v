(** Close the original observation at every reached application and at its
    remaining free insertion, using its actual dependent result calculation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticClauseFormula ArithmeticFormulaActions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingOffsetParameters ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetSetup
 ArithmeticFusedResidualObservation ArithmeticFusedJointPathAbstraction ArithmeticFusedFutureGuardedFrame ArithmeticFusedJointPathLambda ArithmeticFusedScopedPaths ArithmeticFusedFutureGuardedWorld ArithmeticFusedPathAnnotation
 ArithmeticFusedGradedPaths ArithmeticFusedInsertionPaths ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedProductValidity
 ArithmeticFusedIndexedApplicationTerminal ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationPathSyntax
 ArithmeticFusedIndexedApplicationPath ArithmeticFusedIndexedApplicationVertex ArithmeticQuoteOutputSyntax.
Module ArithmeticFusedIndexedApplicationValidity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation joint:=ArithmeticFusedIndexedApplicationVertex.joint.
Local Abbreviation ren:=ArithmeticFusedIndexedApplicationVertex.ren.
Local Abbreviation world p:=(ArithmeticFusedJointPathLambda.world (joint p)).
Local Abbreviation core p:=(ArithmeticFusedFutureGuardedWorld.core (world p)).
Local Abbreviation seed p:=(ArithmeticFusedJointPathLambda.seed (joint p)).
Local Abbreviation grade p:=(ArithmeticFusedJointPathLambda.grade (joint p)).
Local Abbreviation width p:=(ArithmeticFusedJointPathLambda.width0 (joint p)).
Local Abbreviation price p:=(ArithmeticFusedFutureGuardedWorld.price (world p)).
Local Abbreviation qlim:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation V:=ArithmeticFusedResidualObservation.validity. Local Abbreviation term:=ArithmeticFusedResidualObservation.terminal.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node. Local Abbreviation dst:=ArithmeticFusedIndexedApplicationVertex.sort_b.
Local Abbreviation rank p:=(ArithmeticFusedJointPathLambda.rank (joint p)).
Local Abbreviation fee:=ArithmeticFusedIndexedProductValidity.fee.
Local Abbreviation vertex:=ArithmeticFusedIndexedApplicationVertex.vertex.
Local Abbreviation read q n t c:=(fact (ArithmeticTypingOffsetParameters.src_aux q) (Succ (qlim q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;t]).
Local Abbreviation quote q n t:=(ArithmeticQuoteOutputSyntax.certificate true (qlim q) (ArithmeticTypingOffsetParameters.src_aux q) n t).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition data p:=And (ArithmeticFusedIndexedApplicationVertex.resources p) (And (Le (fee (price p)) (qlim (core p)))
 (And (V (world p) (seed p) (grade p) (ArithmeticFusedIndexedApplicationVertex.head_node p))
 (And (V (world p) (seed p) (grade p) (ArithmeticFusedIndexedApplicationVertex.arg_node p))
 (And (V (world p) (seed p) (grade p) (ArithmeticFusedIndexedApplicationVertex.class_node p))
 (V (world p) (seed p) (Succ (grade p)) (ArithmeticFusedJointPathLambda.child (joint p))))))).
Lemma data_ren p f:rename_formula f (data p)=data (ren f p).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticFusedIndexedApplicationPathSyntax.resources_ren,
 ArithmeticFusedIndexedProductValidity.fee_ren,!ArithmeticFusedResidualObservation.validity_ren;reflexivity. Qed.
Definition with_reads G p l n D f u A B C s c z (q:=core p) (d:derives G (data p)) (bn:derives G (Le n (width p)))
 (v:derives G (vertex p l n D f u A B C s)) (ra:derives G (read q n A c)) (ru:derives G (read q n u z)):
 derives G (term (world p) l n D (app f u) C).
Proof.
 pose proof (and_left _ _ _ d) as res. pose proof (and_left _ _ _ res) as input. pose proof (and_left _ _ _ input) as mq.
 pose proof (and_left _ _ _ (and_right _ _ _ input)) as origin.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ input))) as funds.
 pose proof (and_left _ _ _ v) as vs. pose proof (and_left _ _ _ vs) as binder. pose proof (and_left _ _ _ binder) as dom.
 pose proof (and_right _ _ _ (and_right _ _ _ binder)) as st. pose proof (and_left _ _ _ st) as old. pose proof (and_right _ _ _ st) as ch.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ vs)))) as shapes.
 pose proof (and_left _ _ _ (and_left _ _ _ shapes)) as np. pose proof (and_right _ _ _ (and_right _ _ _ shapes)) as typ.
 pose proof (and_right _ _ _ (ArithmeticFusedIndexedApplicationVertex.pi_children G q n A B mq np)) as nb.
 assert (depth:derives G (Le n (price p))) by (eapply transitive;[exact bn|field funds]).
 assert (ba:derives G (Le A (price p))) by (eapply transitive;[field dom|field funds]).
 eapply (ArithmeticFusedIndexedApplicationTerminal.close G (world p) l n D f u A B C (rank p) (ArithmeticFusedIndexedApplicationVertex.index_a p)
 (dst p) (ArithmeticFusedIndexedApplicationVertex.index_b p) c z mq).
 - unfold ArithmeticFusedIndexedApplicationTerminal.observed;repeat apply and_intro;
   first [eapply (ArithmeticFusedResidualObservation.observe G (world p) (seed p) (grade p) (ArithmeticFusedIndexedApplicationVertex.head_node p));[field d|field vs]|
   eapply (ArithmeticFusedResidualObservation.observe G (world p) (seed p) (grade p) (ArithmeticFusedIndexedApplicationVertex.arg_node p));[field d|field vs]|
   eapply (ArithmeticFusedResidualObservation.observe G (world p) (seed p) (grade p) (ArithmeticFusedIndexedApplicationVertex.class_node p));[field d|field vs]|
   eapply (ArithmeticFusedResidualObservation.observe G (world p) (seed p) (grade p) (ArithmeticFusedJointPathLambda.ann (joint p)));[field origin|field binder]|
   eapply (ArithmeticFusedResidualObservation.observe G (world p) (seed p) (Succ (grade p)) (ArithmeticFusedJointPathLambda.child (joint p)));[field d|field ch]].
 - pose proof (ArithmeticTypingOffsetCarrier.normal_subject _ q _ _ mq np) as prodscope.
   pose proof (ArithmeticTypingOffsetCarrier.normal_subject _ q _ _ mq nb) as bodyscope.
   unfold ArithmeticFusedIndexedApplicationTerminal.data;repeat first [assumption|solve [field dom]|solve [field typ]|
      solve [field (and_right _ _ _ old)]|solve [field (and_right _ _ _ (and_left _ _ _ ch))]|solve [field origin]|solve [field input]|apply and_intro].
 - eapply ArithmeticFusedIndexedApplicationSquare.terminal;[exact mq|field res|field v|exact depth|field typ].
Defined.
Definition need G q n t goal (h:derives G (quote q n t))
 (k:forall H f,ArithmeticFusedZeroFrameWitnesses.move G H f->forall c,
 derives H (read (ArithmeticTypingOffsetParameters.rename_parameters f q) (rn f n) (rn f t) c)->derives H (rename_formula f goal)):
 derives G goal.
Proof. eapply ex_elim;[exact h|]. eapply (k _ S);[intros F y;apply under;exact (renaming _ _ S y)|do 2 eapply and_right;apply here]. Defined.
Definition finish G p l n D f u A B C s (q:=core p) (d:derives G (data p)) (bn:derives G (Le n (width p)))
 (v:derives G (vertex p l n D f u A B C s)):derives G (term (world p) l n D (app f u) C).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ d)) as input. pose proof (and_left _ _ _ input) as mq.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ input))) as pay. pose proof (and_left _ _ _ v) as vs.
 pose proof (and_left _ _ _ (and_left _ _ _ vs)) as dom.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ vs)))))) as arg.
 assert (quoted:forall t,derives G (ArithmeticFusedPathAnnotation.state q (width p) (ArithmeticFusedJointPathLambda.nodes (joint p))
 (ArithmeticFusedJointPathLambda.nt (joint p)) (ArithmeticFusedJointPathLambda.supp (joint p)) (ArithmeticFusedJointPathLambda.st (joint p)) n t)->derives G (quote q n t)).
 { intros t h;eapply ArithmeticFusedIndexedProductValidity.quote;[exact mq|field d|eapply transitive;[exact bn|field pay]|eapply transitive;[field h|field pay]|field h]. }
 pose proof (quoted _ arg) as qu.
 eapply (need G q n A);[exact (quoted _ dom)|]. intros H g mv a qa.
 rewrite ArithmeticFusedResidualObservation.terminal_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ qu) as qu';rewrite ArithmeticQuoteOutputSyntax.certificate_rename in qu'.
 eapply (need H (core (ren g p)) (rn g n) (rn g u));[exact qu'|]. intros J h go z qz.
 rewrite ArithmeticFusedResidualObservation.terminal_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ d) as d0;rewrite data_ren in d0;pose proof (go _ d0) as d1;rewrite data_ren in d1.
 pose proof (mv _ v) as v0;rewrite ArithmeticFusedIndexedApplicationPathSyntax.vertex_ren in v0;
 pose proof (go _ v0) as v1;rewrite ArithmeticFusedIndexedApplicationPathSyntax.vertex_ren in v1.
 pose proof (go _ qa) as qa';rewrite fact_rename in qa'.
 exact (with_reads J (ren h (ren g p)) _ _ _ _ _ _ _ _ _ _ _ d1 (go _ (mv _ bn)) v1 qa' qz).
Defined.
Definition equality G p l n D t y V (e:derives G (Eq t y)) (h:derives G (term (world p) l n D y V)):derives G (term (world p) l n D t V).
Proof.
 pose proof (eq_subst G y t (term (ArithmeticFusedFutureGuardedWorld.ren S (world p)) (shift_term l) (shift_term n) (shift_term D) (Var 0) (shift_term V))
 (ArithmeticEquality.symmetry _ _ _ e)) as tr. unfold inst in tr;rewrite !ArithmeticFusedResidualObservation.terminal_sub,
 !ArithmeticFusedFutureGuardedFrame.parameters_inst,!ArithmeticEquality.instantiate_shift_term in tr;exact (tr h).
Defined.
Local Abbreviation path p:= (ArithmeticFusedGradedPaths.path (world p) (seed p) (grade p)).
Local Abbreviation motive:=ArithmeticFusedIndexedApplicationPathSyntax.motive.
Local Abbreviation reach p:=(ArithmeticFusedFutureGuardedWorld.reach (world p)).
Definition endpoint G p base D t V l n Y x U (d:derives G (data p)) (space:derives G (Le (Add base (reach p)) (width p)))
 (root:derives G (motive p base Zero base D t V)) (trail:derives G (path p (node Zero base D t V) (node l n Y x U))):
 derives G (term (world p) l n Y x U).
Proof.
 pose proof (ArithmeticFusedIndexedApplicationPath.on_path G p base Zero base D t V l n Y x U (and_left _ _ _ d) space root trail) as reached.
 pose proof (ArithmeticFusedJointPathAbstraction.spent G (world p) (seed p) (grade p) Zero base D t V l n Y x U (zero _ _) trail) as paid.
 assert (depth:derives G (Le n (width p))) by (eapply left_equality;[apply ArithmeticEquality.symmetry;field reached|eapply transitive;
 [apply ArithmeticAdditionOrder.right_monotone;exact paid|exact space]]).
 pose (cap:=ArithmeticTypingOffsetParameters.offset_bound (core p)). pose (f:=fun i=>5+i).
 eapply (eliminate 5 cap);[|exact (and_right _ _ _ reached)]. unfold raise;rewrite ArithmeticFusedResidualObservation.terminal_ren.
 match goal with |- derives (?h::?K) _=>pose proof (here K h) as row;pose proof (ArithmeticFusedZeroFrameWitnesses.raised 5 cap G h) as carry end.
 pose proof (carry _ d) as d';rewrite data_ren in d'.
 eapply (equality _ (ren f p));[exact (and_left _ _ _ row)|].
 eapply (finish _ (ren f p) (rn f l) (rn f n) (rn f Y) (Var 4) (Var 3) (Var 2) (Var 1) (rn f U) (Var 0));[exact d'|exact (carry _ depth)|exact (and_right _ _ _ row)].
Defined.
Definition valid G p base D t B (d:derives G (data p)) (space:derives G (Le (Add base (reach p)) (width p)))
 (root:derives G (motive p base Zero base D t B)):derives G (V (world p) (seed p) (grade p) (node Zero base D t B)).
Proof.
 pose (f:=fun i=>5+i). pose (cap:=ArithmeticFusedInsertionPaths.limit (world p)).
 apply introduce,imp_intro. match goal with |- derives (?h::?K) _=>pose proof (here K h) as trail;pose proof (ArithmeticFusedZeroFrameWitnesses.raised 5 cap G h) as carry end.
 unfold up in trail;rewrite ArithmeticFusedScopedPaths.node_ren in trail.
 pose proof (carry _ d) as d';rewrite data_ren in d'.
 pose proof (carry _ root) as r';rewrite ArithmeticFusedIndexedApplicationPathSyntax.motive_ren in r'.
 exact (endpoint _ (ren f p) (rn f base) (rn f D) (rn f t) (rn f B)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) d' (carry _ space) r' trail).
Defined.
End ArithmeticFusedIndexedApplicationValidity.
Print Assumptions ArithmeticFusedIndexedApplicationValidity.valid.
