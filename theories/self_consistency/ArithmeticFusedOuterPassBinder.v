(** Compare the actual annotation and body of a product or lambda. Their
    environments come from the two replacement rows. The body comparison
    uses the common shift and the normality proof for its extension. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticRawEnvironmentLaws ArithmeticSharedEnvironmentCarrier
 ArithmeticWorkerBodyZeroSyntax ArithmeticFusedOuterPassSyntax ArithmeticFusedOuterPassViews ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticFusedOuterPassBinderView ArithmeticArgumentPruning.
Module ArithmeticFusedOuterPassBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation kind:=ArithmeticFusedOuterPassBinderView.kind.
Local Abbreviation L:=ArithmeticFusedOuterPassBinderView.lift. Local Abbreviation one:=(Succ Zero).
Local Abbreviation ready:=ArithmeticFusedOuterPassViews.ready. Local Abbreviation rp:=ArithmeticFusedOuterPassViews.raw_point.
Local Abbreviation fields:=ArithmeticFusedOuterPassBinderView.fields. Local Abbreviation maprow S E F:=(ArithmeticRawReplacementProgram.fact
 (raw_table S) (Succ (worker_bound (checker S))) ArithmeticRawReplacementProgram.Map [E;F]).
Local Abbreviation binder l a b:=(binary (tag (kind l)) a b).
Lemma raw_ren S n E t x f:rename_formula f (raw S n E t x)=raw (ren f S) (rn f n) (rn f E) (rn f t) (rn f x).
Proof. apply ArithmeticRawReplacementProgram.fact_rename. Qed.
Lemma wr_ren S n E t v f:rename_formula f (worker S n E t v)=worker (ren f S) (rn f n) (rn f E) (rn f t) (rn f v).
Proof. apply ArithmeticTypedEnvironmentSyntax.replaced_rename. Qed.
Lemma env_ren S n E f:rename_formula f (env S n E)=env (ren f S) (rn f n) (rn f E).
Proof. apply ArithmeticHereditaryNormalSyntax.environment_rename. Qed.
Lemma obs_ren S n x z f:rename_formula f (obs S n x z)=obs (ren f S) (rn f n) (rn f x) (rn f z).
Proof. apply ArithmeticParallelPassObservation.obs_rename. Qed.
Local Ltac moved m h name law:=pose proof (m _ h) as name;rewrite law in name;try rewrite !binary_rename in name.
Definition joined G S l n E a b x v z ax bx D av bv F
 (m:derives G (ready S)) (ih:derives G (earlier S (binder l a b))) (en:derives G (env S n E)) (o:derives G (obs S n x z))
 (raw0:derives G (rp (kind l) S n E a b x ax bx D))
 (w0:derives G (fields l (checker S) one n E a b v av bv F)):derives G (Eq v z).
Proof.
 pose (K:=checker S). pose (mk:=and_left _ _ _ m). pose (mr:=and_left _ _ _ (and_right _ _ _ m)).
 pose (mp:=and_right _ _ _ (and_right _ _ _ m)).
 pose (out:=and_left _ _ _ w0). pose (wa:=and_left _ _ _ (and_right _ _ _ w0)).
 pose (shift:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ w0))). pose (wb:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ w0))).
 pose (ra:=and_left _ _ _ (and_right _ _ _ raw0)).
 assert (rd:derives G (maprow S E D)) by (destruct l;exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ raw0)))).
 assert (rb0:derives G (raw S (Succ n) (L D) b bx)) by (destruct l;exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ raw0)))).
 assert (rf:derives G (maprow S E F)).
 { eapply ArithmeticSharedEnvironmentCarrier.map_to_raw;[apply reflexive|apply reflexive|exact (original_model _ _ mk)|exact (original_model _ _ mk)|
 exact (worker_model _ _ mk)|exact mr|exact shift]. }
 pose (same:=ArithmeticRawEnvironmentLaws.shift_unique _ _ _ _ _ _ _ _ (original_model _ _ mk) mr rd rf).
 assert (rb:derives G (raw S (Succ n) (L F) b bx)).
 { eapply ArithmeticFactTransport.transport;[|exact rb0];split;[apply eq_reflexivity|split;[apply binary_equal;[exact same|apply eq_reflexivity]|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (body_env:derives G (env S (Succ n) (L F))).
 { eapply ArithmeticHereditaryNormalOperations.lifted_normal;[exact mk| | |exact en|exact shift].
   - apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [one;n;E;a;av] 1 wa).
   - apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [one;Succ n;L F;b;bv] 2 wb). }
 pose (ia:=prior G S (binder l a b) a ih (first_bound _ _ _ _)).
 pose (ib:=prior G S (binder l a b) b ih (second_bound _ _ _ _)).
 eapply (ArithmeticFusedOuterPassViews.greedy G S (kind l) n x ax bx z _ mp (and_left _ _ _ raw0) o).
 intros J f move ox oy d.
 assert (first:derives J (Eq (rn f av) ox)).
 { eapply (use_row J (ren f S) (rn f a));[rewrite <-row_ren;exact (move _ ia)|rewrite <-env_ren;exact (move _ en)|
 rewrite <-raw_ren;exact (move _ ra)|rewrite <-wr_ren;exact (move _ wa)|exact (and_left _ _ _ d)]. }
 assert (second:derives J (Eq (rn f bv) oy)).
 { eapply (use_row J (ren f S) (rn f b) (rn f (Succ n)) (rn f (L F)));[rewrite <-row_ren;exact (move _ ib)|
 rewrite <-env_ren;exact (move _ body_env)|rewrite <-raw_ren;exact (move _ rb)|rewrite <-wr_ren;exact (move _ wb)|
 destruct l;exact (and_left _ _ _ (and_right _ _ _ d))]. }
 pose proof (move _ out) as parent;cbn [rename_formula] in parent;rewrite binary_rename in parent;cbn [rename_formula].
 eapply transitivity;[exact parent|eapply transitivity;[apply binary_equal;[exact first|exact second]|apply symmetry;destruct l;exact (and_right _ _ _ (and_right _ _ _ d))]].
Defined.
Definition with_raw G S l n E a b x v z ax bx D (m:derives G (ready S)) (ih:derives G (earlier S (binder l a b))) (en:derives G (env S n E))
 (w:derives G (worker S n E (binder l a b) v)) (o:derives G (obs S n x z)) (r:derives G (rp (kind l) S n E a b x ax bx D)):derives G (Eq v z).
Proof.
 eapply (ArithmeticFusedOuterPassBinderView.open0 G l (checker S) one n E a b v _ (and_left _ _ _ m) w).
 intros J f move av bv F wf. moved move ih ii earlier_ren.
 eapply (joined J (ren f S) l (rn f n) (rn f E) (rn f a) (rn f b) (rn f x) (rn f v) (rn f z) (rn f ax) (rn f bx) (rn f D) av bv F);
 [rewrite <-ArithmeticFusedOuterPassViews.ready_ren;exact (move _ m)|exact ii|rewrite <-env_ren;exact (move _ en)|rewrite <-obs_ren;exact (move _ o)|
 pose proof (move _ r) as rr;unfold rp in rr;rewrite ArithmeticRawReplacementNodeView.point_rename in rr;exact rr|exact wf].
Defined.
Definition agree G S l n E a b x v z (mk:derives G (conditions (checker S))) (mr:derives G (ArithmeticFusedOuterPassViews.raw_model S))
 (mp:derives G (ArithmeticParallelPassObservation.frame (pass S))) (ih:derives G (earlier S (binder l a b))) (en:derives G (env S n E))
 (r:derives G (raw S n E (binder l a b) x)) (w:derives G (worker S n E (binder l a b) v)) (o:derives G (obs S n x z)):derives G (Eq v z).
Proof.
 assert (m:derives G (ready S)) by (apply and_intro;[exact mk|apply and_intro;assumption]).
 eapply (ArithmeticFusedOuterPassViews.raw G S (kind l) n E a b x _ mr r).
 intros J f move ax bx D rr. moved move ih ii earlier_ren. moved move w ww wr_ren.
 eapply (with_raw J (ren f S) l (rn f n) (rn f E) (rn f a) (rn f b) (rn f x) (rn f v) (rn f z) ax bx D);
 [rewrite <-ArithmeticFusedOuterPassViews.ready_ren;exact (move _ m)|exact ii|rewrite <-env_ren;exact (move _ en)|exact ww|rewrite <-obs_ren;exact (move _ o)|exact rr].
Defined.
End ArithmeticFusedOuterPassBinder.
Print Assumptions ArithmeticFusedOuterPassBinder.agree.
