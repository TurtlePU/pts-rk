(** The same annotation, subject and classifier witness the two paths at
    every lambda vertex. The depth of the body is written as [Succ n] both
    before and after an insertion, so the result can feed the next edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable
 ArithmeticTypingOffsetParameters ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths
 ArithmeticFusedScopedPaths ArithmeticFusedResidualObservation ArithmeticFusedGradedPaths ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding
 ArithmeticFusedPathAnnotation ArithmeticFusedJointBinderEdge ArithmeticFusedBinderOffsets
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureBinderChoice ArithmeticOffsetShiftEnvelopes.
Module ArithmeticFusedJointPathLambda.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module F:=ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module E:=ArithmeticFusedBinderOffsets.ArithmeticFusedBinderOffsets.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation lam:=(binary StructuralCodes.TLam).
Local Abbreviation pi:=(binary StructuralCodes.TPi).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let J:=constr:(and_right _ _ _ H) in field J].

Record parameters:=Parameters {world:W.parameters; width0:term; seed:term; grade:term;
 nodes:term; nt:term; supp:term; st:term; rank:term; ann:term; child:term}.
Definition action f P0 Q0:=Parameters Q0 (f (width0 P0)) (f (seed P0)) (f (grade P0))
 (f (nodes P0)) (f (nt P0)) (f (supp P0)) (f (st P0)) (f (rank P0)) (f (ann P0)) (f (child P0)).
Definition ren f P0:=action (rn f) P0 (W.ren f (world P0)).
Definition sub f P0:=action (sb f) P0 (W.sub f (world P0)).
Local Abbreviation core P0:=(W.core (world P0)).
Definition body P0 a m D b t B:=And
 (L.state (core P0) (seed P0) (Succ (grade P0)) m (ext D b))
 (P.path (world P0) (seed P0) (Succ (grade P0)) (child P0) (node a m (ext D b) t B)).
Definition vertex P0 a n D b t B:=And (A.state (core P0) (width0 P0) (nodes P0) (nt P0) (supp P0) (st P0) n b)
 (And (P.path (world P0) (seed P0) (grade P0) (ann P0) (node a n D b (sort (rank P0))))
 (And (L.state (core P0) (seed P0) (grade P0) n D) (body P0 a (Succ n) D b t B))).
Definition point P0 a n D u U b t B:=And (Eq u (lam b t)) (And (Eq U (pi b B)) (vertex P0 a n D b t B)).
Definition value P0 a n D u U:=exists_block 3 (Q.offset_bound (core P0))
 (point (ren (fun i=>3+i) P0) (up 3 a) (up 3 n) (up 3 D) (up 3 u) (up 3 U) (Var 2) (Var 1) (Var 0)).

Lemma body_ren P0 a m D b t B f:rename_formula f (body P0 a m D b t B)=
 body (ren f P0) (rn f a) (rn f m) (rn f D) (rn f b) (rn f t) (rn f B).
Proof. unfold body;cbn [rename_formula];rewrite L.state_ren,P.path_ren,ArithmeticFusedScopedPaths.node_ren,
 ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma body_sub P0 a m D b t B f:subst_formula f (body P0 a m D b t B)=
 body (sub f P0) (sb f a) (sb f m) (sb f D) (sb f b) (sb f t) (sb f B).
Proof. unfold body;cbn [subst_formula];rewrite L.state_sub,P.path_sub,ArithmeticFusedScopedPaths.node_sub;
 unfold binary,unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma vertex_ren P0 a n D b t B f:rename_formula f (vertex P0 a n D b t B)=
 vertex (ren f P0) (rn f a) (rn f n) (rn f D) (rn f b) (rn f t) (rn f B).
Proof. unfold vertex;cbn [rename_formula];rewrite A.state_ren,P.path_ren,ArithmeticFusedScopedPaths.node_ren,
 ArithmeticArgumentPruning.unary_rename,L.state_ren,body_ren;reflexivity. Qed.
Lemma inst0 P0 x:sub (replace_zero x) (ren S P0)=P0.
Proof. destruct P0;unfold sub,ren,action;cbn;f_equal;try apply instantiate_shift_term.
 exact (ArithmeticFusedFutureGuardedFrame.parameters_inst _ _). Qed.
Definition depth_transport G P0 a m m' D b t B (eq:derives G (Eq m m')) (h:derives G (body P0 a m D b t B)):
 derives G (body P0 a m' D b t B).
Proof.
 pose proof (eq_subst G m m' (body (ren S P0) (shift_term a) (Var 0) (shift_term D) (shift_term b)
   (shift_term t) (shift_term B)) eq) as use.
 unfold inst in use;rewrite !body_sub,!inst0,!instantiate_shift_term in use;exact (use h).
Defined.
Lemma value_bounded P0 a n D u U:bounded (value P0 a n D u U).
Proof. apply exists_bounded;unfold point,vertex,body;repeat first [apply A.state_bounded|apply P.path_bounded|
 apply L.state_bounded|apply bounded_and|apply bounded_eq]. Qed.

Definition physical s root reach g N H V T r ann0 child0:=Parameters
 (W.Parameters (target s) root reach (ArithmeticFusedEnvironmentWidth.limit (bound s))) (bound s)
 (F.seed s) g N H V T r ann0 child0.
Lemma physical_ren s root reach g N H V T r ann0 child0 f:
 ren f (physical s root reach g N H V T r ann0 child0)=
 physical (move_setup f s) (rn f root) (rn f reach) (rn f g) (rn f N) (rn f H) (rn f V)
 (rn f T) (rn f r) (rn f ann0) (rn f child0).
Proof.
 assert (world_eq:W.ren f (W.Parameters (target s) root reach (ArithmeticFusedEnvironmentWidth.limit (bound s))) =
   W.Parameters (target (move_setup f s)) (rn f root) (rn f reach)
   (ArithmeticFusedEnvironmentWidth.limit (bound (move_setup f s)))).
 { unfold W.ren;cbn [W.core W.root W.reach W.price];rewrite target_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. }
 assert (seed_eq:rn f (F.seed s)=F.seed (move_setup f s)).
 { unfold F.seed,ArithmeticFusedPhysicalPrices.prefix_bound,ArithmeticFusedFutureObserverChoice.context_head.
   cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename,ArithmeticOffsetShiftEnvelopes.exponent_rename,
   ArithmeticFusedEnvironmentWidth.limit_ren;cbn [map rename_term];rewrite ArithmeticFusedFutureBinderChoice.data_ren;reflexivity. }
 unfold physical,ren,action;cbn [world width0 seed grade nodes nt supp st rank ann child].
 rewrite world_eq,seed_eq;reflexivity.
Qed.
Definition resources P0 i:=And (A.models (core P0) (width0 P0) (nodes P0) (nt P0) (supp P0) (st P0))
 (And (fact (Q.src_original (core P0)) (Succ (Q.src_bound (core P0))) Natural [rank P0;i])
 (And (Le (sort (rank P0)) (Q.src_bound (core P0))) (O.validity (world P0) (seed P0) (grade P0) (ann P0)))).
Lemma resources_ren P0 i f:rename_formula f (resources P0 i)=resources (ren f P0) (rn f i).
Proof. unfold resources;cbn [rename_formula];rewrite A.models_ren,fact_rename,ArithmeticArgumentPruning.unary_rename,
 O.validity_ren;reflexivity. Qed.

Definition request P0 n D b t B d I k X u U:=
 P.possible (world P0) (seed P0) (grade P0) n D (lam b t) (pi b B) d I k X u U.
Lemma request_ren P0 n D b t B d I k X u U f:rename_formula f (request P0 n D b t B d I k X u U)=
 request (ren f P0) (rn f n) (rn f D) (rn f b) (rn f t) (rn f B) (rn f d) (rn f I) (rn f k)
   (rn f X) (rn f u) (rn f U).
Proof. unfold request;rewrite P.possible_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Section Step.
Variables (G:list formula) (s:setup) (v:frame) (w Z root reach g N H V T r i ann0 child0:term).
Let p:=physical s root reach g N H V T r ann0 child0.
Variables (ready:R.ready G s v w Z) (horizon:derives G (Le reach (duration s)))
 (fund:derives G (Le (Succ g) (Add (bound s) (duration s)))) (aux:derives G (resources p i))
 (a n D b t B d I k X u U:term)
 (prior:derives G (vertex p a n D b t B))
 (req:derives G (P.possible (world p) (seed p) g n D (lam b t) (pi b B) d I k X u U))
 (charge:derives G (Le (Add a d) reach)) (depth:derives G (Le (Add n d) (bound s))).

Definition advance_at b' t' B' (off:derives G (E.point (target s) k d b t B u U b' t' B')):
 derives G (point p (Add a d) (Add n d) X u U b' t' B').
Proof.
 pose proof (and_left _ _ _ req) as scoped.
 pose proof (and_left _ _ _ scoped) as request.
 pose proof (and_right _ _ _ (and_right _ _ _ prior)) as states.
 assert (dst:derives G (L.state (target s) (F.seed s) g (Add n d) X)).
 { apply and_intro;[exact (and_right _ _ _ req)|exact (and_right _ _ _ scoped)]. }
 pose proof (ArithmeticFusedJointBinderEdge.advance_observed G s v w Z ready root reach g N H V T r i ann0 child0
  horizon fund ltac:(field aux) ltac:(field aux) ltac:(field aux)
  a n D b d I k X b' t B t' B' ltac:(field prior) ltac:(field prior)
  ltac:(field (and_right _ _ _ states)) ltac:(field states) ltac:(field (and_right _ _ _ states)) dst
  ltac:(field request) charge depth ltac:(field off) ltac:(field off) ltac:(field off)
  (fun ask=>O.edge G (world p) (seed p) g ann0 a n D b (sort r) d I k X b' (sort r)
     ltac:(field aux) ltac:(field prior) charge ask)) as h.
 apply and_intro;[field off|apply and_intro;[field off|]].
 apply and_intro;[field h|apply and_intro;[field h|apply and_intro;[exact dst|]]].
 apply (depth_transport G p (Add a d) (Add (Succ n) d) _ X b' t' B');
 [apply ArithmeticSuccessorDeductions.left_successor|exact (and_right _ _ _ (and_right _ _ _ h))].
Defined.
End Step.

Definition advance G s v w Z root reach g N H V T r i ann0 child0
 (p:=physical s root reach g N H V T r ann0 child0)
 (ready:R.ready G s v w Z) (horizon:derives G (Le reach (duration s)))
 (fund:derives G (Le (Succ g) (Add (bound s) (duration s)))) (aux:derives G (resources p i))
 a n D b t B d I k X u U (prior:derives G (vertex p a n D b t B))
 (req:derives G (request p n D b t B d I k X u U))
 (charge:derives G (Le (Add a d) reach)) (depth:derives G (Le (Add n d) (bound s))):
 derives G (value p (Add a d) (Add n d) X u U).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ req))) as edge.
 assert (cut:derives G (Le k n)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|field (and_left _ _ _ edge)]).
 pose proof (E.extract G (target s) n k d b t B u U
   (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started))
   cut ltac:(field (and_right _ _ _ edge)) ltac:(field (and_left _ _ _ prior))
   ltac:(field (and_left _ _ _ (and_left _ _ _ req))) ltac:(field (and_left _ _ _ (and_left _ _ _ req)))) as offsets.
 pose (limit:=Q.offset_bound (target s)). pose (f:=fun i:nat=>3+i).
 unfold value; eapply (ArithmeticBoundedBlockMapping.map_block 3 limit);[|exact offsets].
 unfold p; fold f; rewrite physical_ren.
 match goal with |- derives ?J _ =>
 assert (mv:forall F0,derives G F0->derives J (rename_formula f F0)) by
   (intros F0 h;apply under;exact (push 3 limit G F0 h)) end.
 pose proof (mv _ aux) as ax;rewrite resources_ren in ax;unfold p in ax;rewrite physical_ren in ax.
 pose proof (mv _ prior) as pv;rewrite vertex_ren in pv;unfold p in pv;rewrite physical_ren in pv.
 pose proof (mv _ req) as rq;rewrite request_ren in rq;unfold p in rq;rewrite physical_ren in rq.
 eapply (advance_at _ (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f root) (rn f reach)
  (rn f g) (rn f N) (rn f H) (rn f V) (rn f T) (rn f r) (rn f i) (rn f ann0) (rn f child0)
  (R.transport _ _ f s v w Z mv ready) (mv _ horizon) (mv _ fund) ax
  (rn f a) (rn f n) (rn f D) (rn f b) (rn f t) (rn f B) (rn f d) (rn f I) (rn f k)
  (rn f X) (rn f u) (rn f U) pv rq (mv _ charge) (mv _ depth) (Var 2) (Var 1) (Var 0)).
 rewrite <-target_ren;apply here.
Defined.
End ArithmeticFusedJointPathLambda.
Print Assumptions ArithmeticFusedJointPathLambda.advance.
