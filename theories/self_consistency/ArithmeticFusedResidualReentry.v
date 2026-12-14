(** Restart a graded path after a captured prefix. A new vertex which
    spends [a] stands for the old vertex which spent [p+a]. The new
    protected root may be deeper; every requested cutoff still respects
    the old root. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin
 ArithmeticFixedOriginInterpretation ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertions
 ArithmeticFusedFutureTyping ArithmeticFusedFutureAnchor ArithmeticFusedScopedPaths ArithmeticFusedInsertionPaths
 ArithmeticFusedGradedPaths ArithmeticFusedPathClosure ArithmeticFusedLookupRecovery ArithmeticFusedGradedLookup
 ArithmeticFusedBinderAllowance ArithmeticFusedResidualObservation ArithmeticFusedVertexInduction
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFuturePhysicalGuard
 ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureGuardedCompletion ArithmeticFusedPhysicalPrices ArithmeticFusedFutureWindow ArithmeticFusedGradedFunding ArithmeticFusedGradedPhysical.
Module ArithmeticFusedResidualReentry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module I:=ArithmeticFusedVertexInduction.ArithmeticFusedVertexInduction.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Local Abbreviation wp:=W.Parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let p:=constr:(and_right _ _ _ h) in field p].

Definition widen G Q r r' e h m n D t A d it k X u V
 (base:derives G (Le r r')) (span:derives G (Le e h))
 (ask:derives G (W.possible (wp Q r' e m) n D t A d it k X u V)):
 derives G (W.possible (wp Q r h m) n D t A d it k X u V).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ ask)) as guard.
 apply and_intro;[|exact (and_right _ _ _ ask)].
 apply and_intro;[|exact (and_right _ _ _ (and_left _ _ _ ask))].
 apply and_intro;[eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact base|field guard]|].
 apply and_intro;[eapply transitive;[field guard|exact span]|exact (and_right _ _ _ (and_right _ _ _ guard))].
Defined.
Definition protect G Q r r' e m n D t A (base:derives G (Le r r'))
 (old:derives G (W.all (wp Q r e m) n D t A)):derives G (W.all (wp Q r' e m) n D t A).
Proof.
 pose (b:=ArithmeticFusedFutureInsertions.box Q).
 pose proof (push 6 b G _ old) as h;unfold raise in h;rewrite W.all_ren in h.
 pose proof (push 6 b G _ base) as moved.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (W.use _ (W.up0 6 (wp Q r e m)) (up 6 n) (up 6 D) (up 6 t) (up 6 A)
   (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact h|].
 eapply (widen _ (Q.up_parameters 6 Q) (up 6 r) (up 6 r') (up 6 e) (up 6 e) (up 6 m));
 [apply under;exact moved|apply reflexive|apply here].
Defined.
Definition paid G p a d e (charge:derives G (Le (Add a d) e)):
 derives G (Le (Add (Add p a) d) (Add p e)).
Proof. eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply ArithmeticAdditionOrder.right_monotone,charge]. Defined.

Definition endpoint G Q seed g x a b n D t A (eq:derives G (Eq a b))
 (trail:derives G (P.path Q seed g x (node a n D t A))):derives G (P.path Q seed g x (node b n D t A)).
Proof.
 pose proof (eq_subst G a b (P.path (W.ren S Q) (shift_term seed) (shift_term g) (shift_term x)
   (node (Var 0) (shift_term n) (shift_term D) (shift_term t) (shift_term A))) eq) as go.
 unfold inst in go;rewrite !P.path_sub,!ArithmeticFusedScopedPaths.node_sub,!instantiate_shift_term in go.
 destruct Q;unfold W.sub,W.ren in go;cbn [W.core W.root W.reach W.price] in go;
 rewrite !Q.parameters_inst,!instantiate_shift_term in go;exact (go trail).
Defined.
Definition value Q r e m seed g x p a n D t A := P.path (wp Q r e m) seed g x (node (Add p a) n D t A).
Lemma value_sub Q r e m seed g x p a n D t A f : subst_formula f (value Q r e m seed g x p a n D t A)=
 value (Q.subst_parameters f Q) (sb f r) (sb f e) (sb f m) (sb f seed) (sb f g) (sb f x) (sb f p) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold value;rewrite P.path_sub,ArithmeticFusedScopedPaths.node_sub;reflexivity. Qed.
Definition motive Q r e m seed g x p := value (Q.up_parameters 5 Q) (up 5 r) (up 5 e) (up 5 m) (up 5 seed) (up 5 g) (up 5 x) (up 5 p)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Lemma motive_ren Q r e m seed g x p f a n D t A : I.value (motive Q r e m seed g x p) (fun i=>Var(f i)) a n D t A=
 value (Q.rename_parameters f Q) (rn f r) (rn f e) (rn f m) (rn f seed) (rn f g) (rn f x) (rn f p) a n D t A.
Proof.
 unfold I.value,motive;rewrite value_sub,!I.bindings_ren_up.
 f_equal;unfold Q.subst_parameters,Q.up_parameters,Q.rename_parameters;rewrite Q.map_parameters_compose.
 apply Q.map_parameters_ext;intro z;apply I.bindings_ren_up.
Qed.
Lemma motive_id Q r e m seed g x p a n D t A : I.value (motive Q r e m seed g x p) Var a n D t A=
 value Q r e m seed g x p a n D t A.
Proof.
 unfold I.value,motive;rewrite value_sub,!I.bindings_up,!subst_term_identity.
 f_equal;unfold Q.subst_parameters,Q.up_parameters,Q.rename_parameters;rewrite Q.map_parameters_compose.
 rewrite <-(Q.map_parameters_identity Q) at 2;apply Q.map_parameters_ext;intro z.
 change (sb (I.bindings Var a n D t A) (up 5 z)=z);rewrite I.bindings_up;apply subst_term_identity.
Qed.
Definition prepend_within G Q r r' p e h m seed g x n D t A a l X u V (base:derives G (Le r r'))
 (span:derives G (Le (Add p e) h))
 (prefix:derives G (P.path (wp Q r h m) seed g x (node p n D t A)))
 (trail:derives G (P.path (wp Q r' e m) seed g (node Zero n D t A) (node a l X u V))):
 derives G (value Q r h m seed g x p a l X u V).
Proof.
 rewrite <-motive_id.
 eapply (I.on_path G (wp Q r' e m) seed g (motive Q r h m seed g x p) Zero n D t A a l X u V).
 - apply P.path_bounded.
 - rewrite motive_id;unfold value;eapply endpoint;[apply symmetry,arithmetic,addition_zero|exact prefix].
 - exact trail.
 - intros J f move z n0 D0 t0 A0 d it k Y y B charge ask before.
   rewrite motive_ren in before|-*;unfold value in before|-*.
   eapply endpoint;[apply ArithmeticAdditionAssociativity.associative|].
   eapply ArithmeticFusedPathClosure.compose;[exact before|].
   eapply (P.edge _ (W.ren f (wp Q r h m)) (rn f seed) (rn f g) (Add (rn f p) z) n0 D0 t0 A0 d it k).
   + eapply transitive;[apply paid,charge|exact (move _ span)].
   + apply and_intro;[apply and_intro;[|exact (and_right _ _ _ (and_left _ _ _ ask))]|exact (and_right _ _ _ ask)].
     eapply (widen _ (Q.rename_parameters f Q) (rn f r) (rn f r') (rn f e));
     [exact (move _ base)|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (move _ span)]|exact (and_left _ _ _ (and_left _ _ _ ask))].
Defined.
Definition prepend G Q r r' p e m seed g x n D t A a l X u V (base:derives G (Le r r'))
 (prefix:derives G (P.path (wp Q r (Add p e) m) seed g x (node p n D t A)))
 (trail:derives G (P.path (wp Q r' e m) seed g (node Zero n D t A) (node a l X u V))):
 derives G (value Q r (Add p e) m seed g x p a l X u V).
Proof. eapply prepend_within;[exact base|apply reflexive|exact prefix|exact trail]. Defined.
Definition terminal_within G Q r r' p e h0 m a n D t A (base:derives G (Le r r'))
 (span:derives G (Le (Add p e) h0))
 (h:derives G (O.terminal (wp Q r h0 m) (Add p a) n D t A)):
 derives G (O.terminal (wp Q r' e m) a n D t A).
Proof.
 pose proof (push 1 e G _ h) as old;unfold raise in old;rewrite O.terminal_ren in old.
 pose proof (push 1 e G _ base) as raised.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (protect _ (Q.up_parameters 1 Q) (up 1 r) (up 1 r') (Var 0) (up 1 m));[apply under;exact raised|].
 eapply (O.select _ (W.up0 1 (wp Q r h0 m)) (up 1 (Add p a)));[apply under;exact old|].
 eapply transitive;[apply paid,here|apply under;exact (push 1 e G _ span)].
Defined.
Definition terminal G Q r r' p e m a n D t A (base:derives G (Le r r'))
 (h:derives G (O.terminal (wp Q r (Add p e) m) (Add p a) n D t A)):
 derives G (O.terminal (wp Q r' e m) a n D t A).
Proof. eapply terminal_within;[exact base|apply reflexive|exact h]. Defined.
Definition reenter_within G Q r r' p e h m seed g x n D t A (base:derives G (Le r r'))
 (span:derives G (Le (Add p e) h))
 (prefix:derives G (P.path (wp Q r h m) seed g x (node p n D t A)))
 (good:derives G (O.validity (wp Q r h m) seed g x)):
 derives G (O.validity (wp Q r' e m) seed g (node Zero n D t A)).
Proof.
 pose (b:=limit (wp Q r' e m)).
 pose proof (push 5 b G _ good) as old;unfold raise in old;rewrite O.validity_ren in old.
 pose proof (push 5 b G _ prefix) as pr;unfold raise in pr;rewrite P.path_ren,ArithmeticFusedScopedPaths.node_ren in pr.
 pose proof (push 5 b G _ base) as root.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?cl::?J) _=>pose proof (here J cl) as trail end.
 unfold up in trail;rewrite ArithmeticFusedScopedPaths.node_ren in trail.
 eapply (terminal_within _ (Q.up_parameters 5 Q) (up 5 r) (up 5 r') (up 5 p) (up 5 e) (up 5 h) (up 5 m));[apply under;exact root|apply under;exact (push 5 b G _ span)|].
 eapply (O.observe _ (W.up0 5 (wp Q r h m)) (up 5 seed) (up 5 g) (up 5 x));
 [apply under;exact old|].
 eapply prepend_within;[apply under;exact root|apply under;exact (push 5 b G _ span)|apply under;exact pr|exact trail].
Defined.
Definition reenter G Q r r' p e m seed g x n D t A (base:derives G (Le r r'))
 (prefix:derives G (P.path (wp Q r (Add p e) m) seed g x (node p n D t A)))
 (good:derives G (O.validity (wp Q r (Add p e) m) seed g x)):
 derives G (O.validity (wp Q r' e m) seed g (node Zero n D t A)).
Proof. eapply reenter_within;[exact base|apply reflexive|exact prefix|exact good]. Defined.
Definition first G Q r m seed g n D t A p X e u V data
 (typed:derives G (ArithmeticFusedFutureAnchor.start Q n D p X e data))
 (root:derives G (Le r n)) (room:derives G (W.room (wp Q r (Add p e) m)))
 (dst:derives G (ArithmeticFusedGradedLookup.state Q seed g (Add n p) X))
 (hu:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero p t u))
 (hv:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero p A V)):
 derives G (P.path (wp Q r (Add p e) m) seed g (node Zero n D t A) (node p (Add n p) X u V)).
Proof.
 pose (high:=wp Q r (Add p e) m).
 pose proof (and_right _ _ _ dst) as recovered.
 assert (small:derives G (Le X (ArithmeticFixedOriginInterpretation.seed Q))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [Add n p;X] 1
     (and_left _ _ _ recovered))|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (pay:derives G (Le p (Q.amount Q))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field typed]).
 assert (old:derives G (ArithmeticFusedFutureTyping.possible Q n D t A p X u V)).
 { apply and_intro;[exact pay|apply and_intro;[exact small|apply and_intro;[field typed|apply and_intro;assumption]]]. }
 pose proof (W.enter G high n p Zero X root (eq_reflexivity _ _) (ArithmeticAdditionCancellation.extend_right G p e) room small) as guard.
 assert (sc:derives G (fact (Q.scope_table Q) (Succ (Q.scope_bound Q)) Context [n;D])) by (field typed).
 pose proof (renaming _ _ S guard) as pg;rewrite W.guard_ren in pg.
 pose proof (renaming _ _ S sc) as pc;rewrite fact_rename in pc.
 pose proof (renaming _ _ S old) as po;rewrite ArithmeticFusedFutureTyping.possible_ren in po.
 pose proof (renaming _ _ S dst) as ps;rewrite ArithmeticFusedGradedLookup.state_ren in ps.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G Q p (and_left _ _ _ typed) pay)|].
 unfold shift_formula;rewrite P.path_ren,!ArithmeticFusedScopedPaths.node_ren.
 pose (Q':=Q.rename_parameters S Q). pose (arg:=shift_term p).
 match goal with |-derives ?J _=>pose proof (ArithmeticFusedFutureInsertions.realized J Q' (shift_term n)
   (shift_term D) (shift_term t) (shift_term A) arg (Var 0) (shift_term X) (shift_term u) (shift_term V)
   (under _ _ _ pc) (under _ _ _ po) (and_left _ _ _ (here _ _)) (and_right _ _ _ (here _ _))) as chosen end.
 eapply endpoint;[apply ArithmeticAdditionOrder.left_zero|].
 eapply (P.edge _ (W.ren S high) (shift_term seed) (shift_term g) Zero (shift_term n) (shift_term D)
   (shift_term t) (shift_term A) arg (Var 0) Zero).
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticAdditionCancellation.extend_right].
 - apply and_intro;[apply and_intro;[|apply under;exact (and_right _ _ _ ps)]|apply under;exact (and_left _ _ _ ps)].
   apply and_intro;[apply and_intro;[apply under;exact pg|exact (and_left _ _ _ chosen)]|exact (and_right _ _ _ chosen)].
Defined.

Import ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module F:=ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Local Abbreviation price0 s := (ArithmeticFusedEnvironmentWidth.limit (bound s)).
Definition physical G s v w Z (ready:R.ready G s v w Z) g t A p X e u V
 (typed:derives G (ArithmeticFusedFutureAnchor.start (target s) (depth v) (context v) p X e (ArithmeticFusedPhysicalPrices.prefix_bound s)))
 (hu:derives G (ArithmeticTypingOffsetOrigin.offset (target s) Zero p t u))
 (hv:derives G (ArithmeticTypingOffsetOrigin.offset (target s) Zero p A V))
 (good:derives G (O.validity (wp (target s) (target_depth v) (Add p e) (price0 s)) (F.seed s) g (node Zero (depth v) (context v) t A))):
 derives G (O.validity (wp (target s) (depth v) e (price0 s)) (F.seed s) g (node Zero (Add (depth v) p) X u V)).
Proof.
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (R.price_eq ready) (R.bound_eq ready)
   (R.facts ready R.Started)) as guard.
 pose proof (ArithmeticFusedGradedPhysical.enter G s v w Z ready p X e typed) as at_zero.
 assert (dst:derives G (ArithmeticFusedGradedLookup.state (target s) (F.seed s) g (Add (depth v) p) X)).
 { apply and_intro;[apply ArithmeticFusedBinderAllowance.seed_envelope|exact (and_right _ _ _ at_zero)].
   eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];field typed. }
 eapply reenter;[field guard| |exact good].
 eapply (first G (target s) (target_depth v) (price0 s) (F.seed s) g (depth v) (context v) t A p X e u V);
   [exact typed|field guard|field guard|exact dst|exact hu|exact hv].
Defined.
End ArithmeticFusedResidualReentry.
Print Assumptions ArithmeticFusedResidualReentry.reenter_within.
Print Assumptions ArithmeticFusedResidualReentry.prepend.
Print Assumptions ArithmeticFusedResidualReentry.reenter.
Print Assumptions ArithmeticFusedResidualReentry.physical.
