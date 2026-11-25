(** Project every bounded graded prefix of an actual product into its two
    dependent formation prefixes. The codomain takes the same table at Succ k. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping
 ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticScopePolynomialRecovery
 ArithmeticRawNormalRecoverySyntax ArithmeticFusedFutureAnchor ArithmeticFusedBinderAllowance ArithmeticWorkerBodyRankOneResult ArithmeticFusedGradedLookup ArithmeticFusedGradedPaths ArithmeticFusedPathAnnotation
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedJointPathLambda ArithmeticFusedJointPathTransport ArithmeticFusedBinderOffsets
 ArithmeticOffsetShiftNodeView ArithmeticFusedPathClosure ArithmeticFusedInsertionPaths ArithmeticFusedVertexInduction ArithmeticFusedIndexedProductEdge.
Module ArithmeticFusedIndexedProductPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module E:=ArithmeticFusedIndexedProductEdge.ArithmeticFusedIndexedProductEdge.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module S0:=ArithmeticFusedJointPathTransport.ArithmeticFusedJointPathTransport.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module K:=ArithmeticFusedVertexInduction.ArithmeticFusedVertexInduction.
Local Abbreviation core p:=(W.core (T.world p)). Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Abbreviation grd p b j:=(fact (Q.src_original (core p)) (Succ (Q.src_bound (core p))) Natural [b;j]).
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition value p a n D b c u U:=exists_block 2 (Q.offset_bound (core p))
 (E.point (S0.lift 2 p) (up 2 a) (up 2 n) (up 2 D) (up 2 b) (up 2 c) (up 2 u) (up 2 U) (Var 1) (Var 0)).
Lemma point_ren p a n D b c u U A B f:rename_formula f (E.point p a n D b c u U A B)=
 E.point (T.ren f p) (rn f a) (rn f n) (rn f D) (rn f b) (rn f c) (rn f u) (rn f U) (rn f A) (rn f B).
Proof. unfold E.point;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,T.vertex_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_sub p a n D b c u U A B f:subst_formula f (E.point p a n D b c u U A B)=
 E.point (T.sub f p) (sb f a) (sb f n) (sb f D) (sb f b) (sb f c) (sb f u) (sb f U) (sb f A) (sb f B).
Proof. unfold E.point;cbn [subst_formula];rewrite S0.vertex_sub;unfold binary,unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma value_ren p a n D b c u U f:rename_formula f (value p a n D b c u U)=
 value (T.ren f p) (rn f a) (rn f n) (rn f D) (rn f b) (rn f c) (rn f u) (rn f U).
Proof. unfold value;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,S0.lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma value_sub p a n D b c u U f:subst_formula f (value p a n D b c u U)=
 value (T.sub f p) (sb f a) (sb f n) (sb f D) (sb f b) (sb f c) (sb f u) (sb f U).
Proof. unfold value;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,S0.lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma funding_ren p size f:rename_formula f (E.funding p size)=E.funding (T.ren f p) (rn f size).
Proof. unfold E.funding,ArithmeticFusedGradedLookup.room;cbn [rename_formula];rewrite ArithmeticFusedFutureAnchor.floor_ren,ArithmeticFusedBinderAllowance.cap_ren,!ArithmeticWorkerBodyRankOneResult.code_rename,
 ArithmeticCallSyntax.invoke_rename,ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename;
 cbn [map];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition inputs p size i b j:=And (ArithmeticTypingOffsetSetup.conditions (core p)) (And (T.resources p i)
 (And (E.funding p size) (And (grd p b j) (Le (sort b) (Q.src_bound (core p)))))).
Lemma inputs_ren p size i b j f:rename_formula f (inputs p size i b j)=inputs (T.ren f p) (rn f size) (rn f i) (rn f b) (rn f j).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,T.resources_ren,funding_ren,fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition pack G p a n D b c A B (ba:derives G (Le A (Q.offset_bound (core p)))) (bb:derives G (Le B (Q.offset_bound (core p))))
 (vertex:derives G (T.vertex p a n D A B (sort b))):derives G (value p a n D b c (pi A B) (sort c)).
Proof. unfold value;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>B|_=>A end));
 [intros [|[|i]] hi;try lia;assumption|]. rewrite point_sub,S0.assigned,!ArithmeticLocalAssignments.assign_up.
 apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact vertex]]. Defined.
Definition motive p base b c a n D t U:=And (Eq n (Add base a)) (value p a n D b c t U).
Lemma motive_sub p base b c a n D t U f:subst_formula f (motive p base b c a n D t U)=
 motive (T.sub f p) (sb f base) (sb f b) (sb f c) (sb f a) (sb f n) (sb f D) (sb f t) (sb f U).
Proof. unfold motive;cbn [subst_formula];rewrite value_sub;reflexivity. Qed.
Lemma motive_ren p base b c a n D t U f:rename_formula f (motive p base b c a n D t U)=
 motive (T.ren f p) (rn f base) (rn f b) (rn f c) (rn f a) (rn f n) (rn f D) (rn f t) (rn f U).
Proof. unfold motive;cbn [rename_formula];rewrite value_ren;reflexivity. Qed.
Lemma motive_bounded p base b c a n D t U:bounded (motive p base b c a n D t U).
Proof. apply bounded_and;[constructor|apply exists_bounded];unfold E.point,T.vertex,T.body;
 repeat first [apply ArithmeticFusedPathAnnotation.state_bounded|apply P.path_bounded|apply ArithmeticFusedGradedLookup.state_bounded|apply bounded_and|apply bounded_eq]. Qed.
Definition matrix p base b c:=motive (S0.lift 5 p) (up 5 base) (up 5 b) (up 5 c) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Lemma matrix_ren p base b c f a n D t U:K.value (matrix p base b c) (fun i=>Var (f i)) a n D t U=
 motive (T.ren f p) (rn f base) (rn f b) (rn f c) a n D t U.
Proof. rewrite K.eval_renaming;unfold matrix;rewrite motive_ren,S0.lift_ren,!ArithmeticBoundedClauseSyntax.up_rename,motive_sub,S0.assigned,!ArithmeticLocalAssignments.assign_up;reflexivity. Qed.
Lemma matrix_init p base b c a n D t U:K.value (matrix p base b c) Var a n D t U=motive p base b c a n D t U.
Proof. rewrite K.eval_initial;unfold matrix;rewrite motive_sub,S0.assigned,!ArithmeticLocalAssignments.assign_up;reflexivity. Qed.
Definition names G p n D t U A B c d I k Y u V (et:derives G (Eq t (pi A B))) (eu:derives G (Eq U (sort c)))
 (req:derives G (S0.query p n D t U d I k Y u V)):derives G (S0.query p n D (pi A B) (sort c) d I k Y u V).
Proof.
 pose proof (eq_subst G t (pi A B) (S0.query (T.ren S p) (shift_term n) (shift_term D) (Var 0) (shift_term U)
  (shift_term d) (shift_term I) (shift_term k) (shift_term Y) (shift_term u) (shift_term V)) et) as left.
 pose proof (eq_subst G U (sort c) (S0.query (T.ren S p) (shift_term n) (shift_term D) (shift_term (pi A B)) (Var 0)
  (shift_term d) (shift_term I) (shift_term k) (shift_term Y) (shift_term u) (shift_term V)) eu) as right.
 unfold inst in left,right;rewrite !S0.query_sub,!T.inst0,!instantiate_shift_term in left,right;exact (right (left req)). Defined.
Local Ltac moved h r f mv:=let h0:=fresh in pose proof (mv _ h) as h0;rewrite r in h0;exact h0.
Definition advance G p size i b j c a n D A B d I k Y u U (all:derives G (inputs p size i b j))
 (prev:derives G (T.vertex p a n D A B (sort b))) (req:derives G (S0.query p n D (pi A B) (sort c) d I k Y u U))
 (charge:derives G (Le (Add a d) (W.reach (T.world p)))) (depth:derives G (Le (Add n d) (T.width0 p))):
 derives G (value p (Add a d) (Add n d) Y b c u U).
Proof.
 pose (q:=core p). pose (f:=fun l=>2+l). pose (cap:=Q.offset_bound q).
 pose proof (ArithmeticFusedBinderOffsets.view G ArithmeticBinaryConstructors.PiNode q k d A B u ltac:(field all)
   (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ req))))) as seen.
 unfold value;eapply (ArithmeticBoundedBlockMapping.map_block 2 cap);[|exact seen].
 match goal with |- derives ?J _=>assert (mv:forall F,derives G F->derives J (rename_formula f F)) by (intros F h;apply under;exact (push 2 cap G F h)) end.
 pose proof (mv _ all) as ax;rewrite inputs_ren in ax. pose proof (mv _ prev) as pv;rewrite T.vertex_ren,ArithmeticArgumentPruning.unary_rename in pv.
 pose proof (mv _ req) as rq;rewrite S0.query_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in rq.
 eapply (E.advance_at _ (T.ren f p) (rn f size) (rn f i) (rn f b) (rn f j) (rn f c) (rn f a) (rn f n) (rn f D)
   (rn f A) (rn f B) (rn f d) (rn f I) (rn f k) (rn f Y) (rn f u) (rn f U) (Var 1) (Var 0));
 [field ax|field ax|field ax|field ax|field ax|exact pv|exact rq|exact (mv _ charge)|exact (mv _ depth)|apply here].
Defined.
Definition step G p base size i b j c a n D t V d I k Y u U (all:derives G (inputs p size i b j))
 (room:derives G (Le (Add base (W.reach (T.world p))) (T.width0 p))) (prev:derives G (motive p base b c a n D t V))
 (req:derives G (S0.query p n D t V d I k Y u U)) (charge:derives G (Le (Add a d) (W.reach (T.world p)))):
 derives G (motive p base b c (Add a d) (Add n d) Y u U).
Proof.
 assert (eq:derives G (Eq (Add n d) (Add base (Add a d)))) by
 (eapply ArithmeticEquality.transitivity;[apply addition;[field prev|apply eq_reflexivity]|apply ArithmeticAdditionAssociativity.associative]).
 assert (depth:derives G (Le (Add n d) (T.width0 p))) by
 (eapply left_equality;[apply symmetry;exact eq|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact room]]).
 apply and_intro;[exact eq|]. pose (cap:=Q.offset_bound (core p)). pose (f:=fun l=>2+l).
 eapply (eliminate 2 cap);[|exact (and_right _ _ _ prev)]. unfold raise;rewrite value_ren.
 match goal with |- derives (?H::?J) _=>assert (mv:forall F,derives G F->derives (H::J) (rename_formula f F)) by (intros F h;apply under;exact (push 2 cap G F h));
 pose proof (here J H) as vertex end.
 pose proof (mv _ all) as ax;rewrite inputs_ren in ax. pose proof (mv _ req) as rq;rewrite S0.query_ren in rq.
 eapply (advance _ (T.ren f p) (rn f size) (rn f i) (rn f b) (rn f j) (rn f c) (rn f a) (rn f n) (rn f D)
    (Var 1) (Var 0) (rn f d) (rn f I) (rn f k) (rn f Y) (rn f u) (rn f U));[exact ax|field vertex| |exact (mv _ charge)|exact (mv _ depth)].
 eapply names;[field vertex|field vertex|exact rq].
Defined.
Definition on_path G p base size i b j c a n D t V a' n' Y u U (all:derives G (inputs p size i b j))
 (room:derives G (Le (Add base (W.reach (T.world p))) (T.width0 p)))
 (start:derives G (motive p base b c a n D t V))
 (path:derives G (P.path (T.world p) (T.seed p) (T.grade p) (node a n D t V) (node a' n' Y u U))):
 derives G (motive p base b c a' n' Y u U).
Proof.
 rewrite <-matrix_init;eapply (K.on_path G (T.world p) (T.seed p) (T.grade p) (matrix p base b c) a n D t V).
 - apply motive_bounded.
 - rewrite matrix_init;exact start.
 - exact path.
 - intros H f mv a0 n0 D0 t0 V0 d I k X y C paid req prev. rewrite matrix_ren in prev|-*.
   eapply (step H (T.ren f p) (rn f base) (rn f size) (rn f i) (rn f b) (rn f j) (rn f c) a0 n0 D0 t0 V0 d I k X y C);
    [moved all inputs_ren f mv|exact (mv _ room)|exact prev|exact req|exact paid].
Defined.
End ArithmeticFusedIndexedProductPath.
Print Assumptions ArithmeticFusedIndexedProductPath.on_path.
