(** Follow a lambda and its product classifier along one retained path.
    The vertex equation pays for the actual target depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionAssociativity ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths
 ArithmeticFusedVertexInduction ArithmeticFormulaSubstitution ArithmeticFusedGradedLookup ArithmeticFusedPathClosure ArithmeticFusedPathAnnotation ArithmeticFusedJointPathLambda
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedQuotation ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices.
Module ArithmeticFusedJointPathTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module K:=ArithmeticFusedVertexInduction.ArithmeticFusedVertexInduction.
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

Definition lift n:=T.ren (fun i=>n+i).
Lemma lift_ren n p f:T.ren (ArithmeticClauseRenaming.lift_many n f) (lift n p)=lift n (T.ren f p).
Proof. destruct p;unfold lift,T.ren,T.action;cbn;f_equal;first [apply W.ren_up|apply ArithmeticBoundedClauseSyntax.up_rename]. Qed.
Lemma lift_sub n p f:T.sub (ArithmeticGroundHornSyntax.lifts n f) (lift n p)=lift n (T.sub f p).
Proof. destruct p;unfold lift,T.ren,T.sub,T.action;cbn;f_equal;first [apply W.sub_up|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma assigned n p f:T.sub (ArithmeticLocalAssignments.assign n f) (lift n p)=p.
Proof. destruct p;unfold lift,T.ren,T.sub,T.action;cbn;f_equal;first [apply W.sub_assign|apply ArithmeticLocalAssignments.assign_up]. Qed.
Lemma vertex_sub p a n D b t B f:subst_formula f (T.vertex p a n D b t B)=
 T.vertex (T.sub f p) (sb f a) (sb f n) (sb f D) (sb f b) (sb f t) (sb f B).
Proof. unfold T.vertex;cbn [subst_formula];rewrite A.state_sub,P.path_sub,H.node_sub,ArithmeticTypedVariable.unary_subst,
 L.state_sub,T.body_sub;reflexivity. Qed.
Lemma point_sub p a n D x U b t B f:subst_formula f (T.point p a n D x U b t B)=
 T.point (T.sub f p) (sb f a) (sb f n) (sb f D) (sb f x) (sb f U) (sb f b) (sb f t) (sb f B).
Proof. unfold T.point;cbn [subst_formula];rewrite vertex_sub;unfold binary,unary,atom;
 rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma point_ren p a n D x U b t B f:rename_formula f (T.point p a n D x U b t B)=
 T.point (T.ren f p) (rn f a) (rn f n) (rn f D) (rn f x) (rn f U) (rn f b) (rn f t) (rn f B).
Proof. unfold T.point;cbn [rename_formula];rewrite T.vertex_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma value_sub p a n D x U f:subst_formula f (T.value p a n D x U)=
 T.value (T.sub f p) (sb f a) (sb f n) (sb f D) (sb f x) (sb f U).
Proof. unfold T.value;fold (lift 3 p) (lift 3 (T.sub f p));rewrite ArithmeticGroundHornSyntax.block_subst,point_sub, (lift_sub 3 p f),
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma value_ren p a n D x U f:rename_formula f (T.value p a n D x U)=
 T.value (T.ren f p) (rn f a) (rn f n) (rn f D) (rn f x) (rn f U).
Proof. unfold T.value;fold (lift 3 p) (lift 3 (T.ren f p));rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren, (lift_ren 3 p f),
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.

Definition pack G p a n D b t B (vb:derives G (Le b (Q.offset_bound (core p))))
 (vt:derives G (Le t (Q.offset_bound (core p)))) (vB:derives G (Le B (Q.offset_bound (core p))))
 (v:derives G (T.vertex p a n D b t B)):derives G (T.value p a n D (lam b t) (pi b B)).
Proof.
 unfold T.value;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>B|1=>t|_=>b end)).
 - intros [|[|[|i]]] fit;try lia;assumption.
 - fold (lift 3 p);rewrite point_sub,(assigned 3 p),!ArithmeticLocalAssignments.assign_up.
   apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact v]].
Defined.

Definition motive p base a n D t B:=And (Eq n (Add base a)) (T.value p a n D t B).
Lemma motive_sub p base a n D t B f:subst_formula f (motive p base a n D t B)=
 motive (T.sub f p) (sb f base) (sb f a) (sb f n) (sb f D) (sb f t) (sb f B).
Proof. unfold motive;cbn [subst_formula];rewrite value_sub;reflexivity. Qed.
Lemma motive_ren p base a n D t B f:rename_formula f (motive p base a n D t B)=
 motive (T.ren f p) (rn f base) (rn f a) (rn f n) (rn f D) (rn f t) (rn f B).
Proof. unfold motive;cbn [rename_formula];rewrite value_ren;reflexivity. Qed.
Lemma motive_bounded p base a n D t B:bounded (motive p base a n D t B).
Proof. apply bounded_and;[constructor|apply T.value_bounded]. Qed.

Definition matrix p base:=motive (lift 5 p) (up 5 base) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Lemma matrix_ren p base f a n D t B:K.value (matrix p base) (fun i=>Var (f i)) a n D t B=
 motive (T.ren f p) (rn f base) a n D t B.
Proof. rewrite K.eval_renaming;unfold matrix;rewrite motive_ren,lift_ren,ArithmeticBoundedClauseSyntax.up_rename,
 motive_sub,assigned,ArithmeticLocalAssignments.assign_up;reflexivity. Qed.
Lemma matrix_init p base a n D t B:K.value (matrix p base) Var a n D t B=motive p base a n D t B.
Proof. rewrite K.eval_initial;unfold matrix;rewrite motive_sub,assigned,ArithmeticLocalAssignments.assign_up;reflexivity. Qed.

Definition query p n D x U d I k X u V:=P.possible (T.world p) (T.seed p) (T.grade p) n D x U d I k X u V.
Lemma query_sub p n D x U d I k X u V f:subst_formula f (query p n D x U d I k X u V)=
 query (T.sub f p) (sb f n) (sb f D) (sb f x) (sb f U) (sb f d) (sb f I) (sb f k) (sb f X) (sb f u) (sb f V).
Proof. unfold query;rewrite P.possible_sub;reflexivity. Qed.
Lemma query_ren p n D x U d I k X u V f:rename_formula f (query p n D x U d I k X u V)=
 query (T.ren f p) (rn f n) (rn f D) (rn f x) (rn f U) (rn f d) (rn f I) (rn f k) (rn f X) (rn f u) (rn f V).
Proof. unfold query;rewrite P.possible_ren;reflexivity. Qed.
Definition heads G p n D x U b t B d I k X u V
 (ex:derives G (Eq x (lam b t))) (eU:derives G (Eq U (pi b B))) (req:derives G (query p n D x U d I k X u V)):
 derives G (T.request p n D b t B d I k X u V).
Proof.
 pose proof (eq_subst G x (lam b t) (query (T.ren S p) (shift_term n) (shift_term D) (Var 0) (shift_term U)
  (shift_term d) (shift_term I) (shift_term k) (shift_term X) (shift_term u) (shift_term V)) ex) as move_x.
 pose proof (eq_subst G U (pi b B) (query (T.ren S p) (shift_term n) (shift_term D) (shift_term (lam b t)) (Var 0)
  (shift_term d) (shift_term I) (shift_term k) (shift_term X) (shift_term u) (shift_term V)) eU) as move_U.
 unfold inst in move_x,move_U;rewrite !query_sub,!T.inst0,!instantiate_shift_term in move_x,move_U;exact (move_U (move_x req)).
Defined.

Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z root reach g N Y V H0 r i ann0 child0:term).
Let p:=T.physical s root reach g N Y V H0 r ann0 child0.
Variables (ready:R.ready G s v w Z).
Definition small x (cost:derives G (Le x (ArithmeticFusedEnvironmentWidth.limit (bound s)))) :
 derives G (Le x (Q.offset_bound (target s))).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started)) as valid.
 eapply transitive;[exact (ArithmeticFusedFutureGuardedQuotation.credit G s x
   (transitive _ _ _ _ cost (ArithmeticFusedPhysicalPrices.allowance_price _ _ _ _ _ ready)))|].
 eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound _ _ valid)|].
 eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|
 exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ valid))].
Defined.
Definition initial b t B
 (start:ann0=node Zero (depth v) (context v) b (sort r))
 (subterm:child0=node Zero (Succ (depth v)) (ext (context v) b) t B)
 (ax:derives G (A.state (target s) (bound s) N Y V H0 (depth v) b))
 (par:derives G (L.state (target s) (T.seed p) g (depth v) (context v)))
 (body:derives G (L.state (target s) (T.seed p) (Succ g) (Succ (depth v)) (ext (context v) b)))
 (ann_fit:derives G (Le ann0 (ArithmeticFusedInsertionPaths.limit (T.world p))))
 (body_fit:derives G (Le child0 (ArithmeticFusedInsertionPaths.limit (T.world p))))
 (bb:derives G (Le b (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bt:derives G (Le t (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bB:derives G (Le B (ArithmeticFusedEnvironmentWidth.limit (bound s)))) :
 derives G (motive p (depth v) Zero (depth v) (context v) (lam b t) (pi b B)).
Proof.
 apply and_intro;[apply symmetry,arithmetic,addition_zero|].
 apply pack;[exact (small b bb)|exact (small t bt)|exact (small B bB)|].
 apply and_intro;[exact ax|apply and_intro;[|apply and_intro;[exact par|apply and_intro;[exact body|]]]].
 - change (derives G (P.path (T.world p) (T.seed p) g ann0 (node Zero (depth v) (context v) b (sort r)))).
   rewrite <-start;apply ArithmeticFusedPathClosure.identity,ann_fit.
 - change (derives G (P.path (T.world p) (T.seed p) (Succ g) child0 (node Zero (Succ (depth v)) (ext (context v) b) t B))).
   rewrite <-subterm;apply ArithmeticFusedPathClosure.identity,body_fit.
Defined.

Variables (horizon:derives G (Le reach (duration s))) (fund:derives G (Le (Succ g) (Add (bound s) (duration s))))
 (aux:derives G (T.resources p i)) (base:term) (room:derives G (Le (Add base reach) (bound s))).
Definition step a n D x U d I k X u C
 (earlier:derives G (motive p base a n D x U)) (req:derives G (query p n D x U d I k X u C))
 (charge:derives G (Le (Add a d) reach)):
 derives G (motive p base (Add a d) (Add n d) X u C).
Proof.
 assert (eq:derives G (Eq (Add n d) (Add base (Add a d)))).
 { eapply ArithmeticEquality.transitivity;[apply addition;[exact (and_left _ _ _ earlier)|apply eq_reflexivity]|
    apply ArithmeticAdditionAssociativity.associative]. }
 assert (depth:derives G (Le (Add n d) (bound s))).
 { eapply left_equality;[apply symmetry;exact eq|]. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact room]. }
 apply and_intro;[exact eq|].
 pose (limit:=Q.offset_bound (target s)). pose (f:=fun j:nat=>3+j).
 eapply (eliminate 3 limit);[|exact (and_right _ _ _ earlier)]. unfold raise;rewrite value_ren;unfold p;rewrite T.physical_ren.
 match goal with |- derives ?J _ =>
 assert (mv:forall F0,derives G F0->derives J (rename_formula f F0)) by
   (intros F0 h;apply under;exact (push 3 limit G F0 h)) end.
 pose proof (mv _ aux) as ax;rewrite T.resources_ren in ax;unfold p in ax;rewrite T.physical_ren in ax.
 pose proof (mv _ req) as rq;rewrite query_ren in rq;unfold p in rq;rewrite T.physical_ren in rq.
 match goal with |- derives (?F0::?J) _=>pose proof (here J F0) as prev end.
 eapply (T.advance _ (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f root) (rn f reach)
  (rn f g) (rn f N) (rn f Y) (rn f V) (rn f H0) (rn f r) (rn f i) (rn f ann0) (rn f child0)
  (R.transport _ _ f s v w Z mv ready) (mv _ horizon) (mv _ fund) ax
  (rn f a) (rn f n) (rn f D) (Var 2) (Var 1) (Var 0) (rn f d) (rn f I) (rn f k) (rn f X) (rn f u) (rn f C));
 [field prev| |exact (mv _ charge)|exact (mv _ depth)].
 eapply heads;[field prev|field prev|exact rq].
Defined.
End Physical.
Section Reachability.
Variables (G:list formula) (s:setup) (v:frame) (w Z root reach g N Y V H0 r i ann0 child0:term).
Let p:=T.physical s root reach g N Y V H0 r ann0 child0.
Variables (ready:R.ready G s v w Z) (horizon:derives G (Le reach (duration s)))
 (fund:derives G (Le (Succ g) (Add (bound s) (duration s)))) (aux:derives G (T.resources p i))
 (base:term) (room:derives G (Le (Add base reach) (bound s))).
Definition on_path a n D t B a' n' D' u U
 (initial0:derives G (motive p base a n D t B))
 (path:derives G (P.path (T.world p) (T.seed p) g (node a n D t B) (node a' n' D' u U))):
 derives G (motive p base a' n' D' u U).
Proof.
 rewrite <-matrix_init;eapply (K.on_path G (T.world p) (T.seed p) g (matrix p base) a n D t B).
 - apply motive_bounded.
 - rewrite matrix_init;exact initial0.
 - exact path.
 - intros J f mv a0 n0 D0 t0 A0 d I k X y C paid request prev.
   rewrite matrix_ren in prev|-*. unfold p in prev|-*;rewrite T.physical_ren in prev|-*.
   pose proof (mv _ aux) as ax;rewrite T.resources_ren in ax;unfold p in ax;rewrite T.physical_ren in ax.
   change (derives J (query (T.ren f p) n0 D0 t0 A0 d I k X y C)) in request.
   unfold p in request;rewrite T.physical_ren in request.
   exact (step J (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f root) (rn f reach)
    (rn f g) (rn f N) (rn f Y) (rn f V) (rn f H0) (rn f r) (rn f i) (rn f ann0) (rn f child0)
    (R.transport G J f s v w Z mv ready) (mv _ horizon) (mv _ fund) ax (rn f base) (mv _ room)
    a0 n0 D0 t0 A0 d I k X y C prev request paid).
Defined.
End Reachability.
End ArithmeticFusedJointPathTransport.
Print Assumptions ArithmeticFusedJointPathTransport.initial.
Print Assumptions ArithmeticFusedJointPathTransport.on_path.
