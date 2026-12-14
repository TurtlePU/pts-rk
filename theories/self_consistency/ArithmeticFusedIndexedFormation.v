(** Recover the original-observer entries of an opened physical binder in
    the compact worker. The worker heads themselves bound the two answers.
    The temporary binder observer and its witness width disappear. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroVariable
 ArithmeticFusedZeroReentry ArithmeticUniformRawReplacement ArithmeticFusedMixedTelescope ArithmeticFusedSpineImages
 ArithmeticEnvironmentLookupReconstruction ArithmeticModelCarrier ArithmeticFusedTerminalEnvironment.
Module ArithmeticFusedIndexedFormation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module T:=ArithmeticFusedMixedTelescope.ArithmeticFusedMixedTelescope.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h) in field h'].

Definition support O K S b n k C E:=And (conditions K)
 (And (Le (syntax_bound K) (syntax_bound S)) (And (Le (worker_bound K) (worker_bound S))
 (And (ArithmeticFusedZeroReentry.reserve K b) (And (Le (T.get_limit b) (worker_bound K))
 (And (Le n b) (And (Le k b) (And (Le E b) (And (Le (syntax_bound O) b)
 (And (T.lookup_scopes O K k C) (ArithmeticFusedSpineImages.images K k E)))))))))).
Lemma support_ren O K S b n k C E f:rename_formula f (support O K S b n k C E)=
 support (rename_parameters f O) (rename_parameters f K) (rename_parameters f S)
 (rn f b) (rn f n) (rn f k) (rn f C) (rn f E).
Proof. unfold support;cbn [rename_formula];rewrite conditions_rename,ArithmeticFusedZeroReentry.reserve_rename,
 T.lookup_scopes_ren,ArithmeticFusedSpineImages.images_ren; reflexivity. Qed.

Definition value G O K S J0 S0 b n k C D E i A y B
 (h:derives G (support O K S b n k C E)) (ms:derives G (conditions S))
 (st:derives G (scoped S n k E)) (ne:derives G (ArithmeticHereditaryNormalSyntax.environment S n E))
 (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup O C i A))
 (large:derives G (J.value S0 S J0 Zero k C n D E i A y B)):
 derives G (J.witness O K J0 (worker_bound K) Zero k C n D E i A).
Proof.
 assert (mk:derives G (conditions K)) by (field h).
 pose proof (and_left _ _ _ large) as gy.
 assert (ey:derives G (Le (Succ y) E)) by (eapply ArithmeticEnvironmentLookupReconstruction.value_bound;
   [exact (worker_model _ _ ms)|exact gy]).
 assert (gc:derives G (get K E i y)).
 { eapply ArithmeticEnvironmentLookupReconstruction.reconstruct;
   [exact (worker_model _ _ ms)|exact (worker_model _ _ mk)|exact gy|].
   eapply (T.get_room G K b);[field h|field h|eapply transitive;[eapply transitive;[apply successor_right,reflexive|exact bi]|field h]|
   eapply transitive;[eapply transitive;[apply successor_right,reflexive|exact ey]|field h]]. }
 assert (sx:derives G (T.scope S k A)).
 { eapply (ArithmeticModelCarrier.original_fact _ (syntax_bound K) (syntax_bound S));[field h|exact (original_model _ _ mk)|
   exact (original_model _ _ ms)|eapply T.lookup_scope_use;[field h|exact lk]]. }
 assert (rc:derives G (replaced K Zero n E A B)).
 { eapply (ArithmeticFusedZeroReentry.recover G S K b n k E A B).
   apply and_intro;[exact ms|apply and_intro;[exact mk|apply and_intro]].
   - unfold ArithmeticUniformRawReplacement.inputs;do 7 (apply and_intro;[first[exact (original_model _ _ ms)|
       exact (worker_model _ _ ms)|exact st|exact sx|field h]|]).
     eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 2 lk)|field h].
   - apply and_intro;[field large|apply and_intro;[exact ne|apply and_intro;[field h|apply and_intro;field h]]]. }
 eapply (J.witness_intro G O K J0 (worker_bound K) Zero k C n D E i A y B).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [E;i;y] 2 gc).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;n;E;A;B] 4 rc).
 - exact gc.
 - exact rc.
 - field large.
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (ArithmeticFusedSpineImages.use G K k E i y ltac:(field h) bi gc)|apply here].
Defined.

Definition entry G F0 (v:nat->term) K b k C i A (ready:M.ready G F0)
 (h:derives G (support (F.origin F0) K (F.terminal F0) b (v 12) k C (v 14)))
 (state:derives G (F.state F0 v k C)) (bi:derives G (Le (Succ i) k))
 (lk:derives G (lookup (F.origin F0) C i A)):
 derives G (J.witness (F.origin F0) K (F.destination F0) (worker_bound K) Zero k C (v 12) (v 13) (v 14) i A).
Proof.
 pose proof (M.terminal_cover _ _ _ _ _ ready state) as cover.
 pose proof (ArithmeticFusedZeroFrameBounds.terminal_environment _ _ _ _ _ state (ready M.terminal_model) cover) as pair0.
 pose proof (ArithmeticFusedZeroVariable.witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (M.interpreted_frame _ _ _ _ _ ready state) (ArithmeticFusedZeroFrameBounds.environment _ _ _ _ _ state)
   (ArithmeticFusedZeroFrameBounds.local_conditions _ _ _ _ _ state) (ready M.terminal_model) cover bi lk) as wit.
 unfold J.witness in wit;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact wit];unfold raise;rewrite J.witness_rename.
 match goal with |-derives ?H _=>pose (mv:=V.raised 2 (v 11) G _ : V.move G H (fun i=>2+i)) end.
 pose proof (mv _ h) as hh;rewrite support_ren in hh.
 pose proof (mv _ pair0) as env;cbn [rename_formula] in env;rewrite scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename in env.
 pose proof (mv _ lk) as ll;rewrite lookup_rename in ll.
 eapply (value _ (up_parameters 2 (F.origin F0)) (up_parameters 2 K) (up_parameters 2 (F.terminal F0))
   (up_parameters 2 (F.destination F0)) (up_parameters 2 (F.classes F0)) (up 2 b) (up 2 (v 12))
   (up 2 k) (up 2 C) (up 2 (v 13)) (up 2 (v 14)) (up 2 i) (up 2 A) (Var 1) (Var 0));[exact hh|
   exact ((V.ready_at _ _ _ mv F0 ready) M.terminal_model)|field env|field env|exact (mv _ bi)|exact ll|apply here].
Defined.

Definition environment G F0 (v:nat->term) K b k C (ready:M.ready G F0)
 (h:derives G (support (F.origin F0) K (F.terminal F0) b (v 12) k C (v 14)))
 (state:derives G (F.state F0 v k C)) (sc:derives G (scoped K (v 12) k (v 14)))
 (ne:derives G (ArithmeticHereditaryNormalSyntax.environment K (v 12) (v 14))):
 derives G (J.environment (F.origin F0) K (F.destination F0) (worker_bound K) Zero k C (v 12) (v 13) (v 14)).
Proof.
 apply and_intro;[exact sc|apply and_intro;[exact ne|]].
 unfold J.entries,J.point;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |-derives ?H _=>assert (mv:V.move G H (fun i=>2+i)) by
   (intros X hx;do 2 apply under;exact (ArithmeticBoundedQuantifierBlocks.push 2 (syntax_bound (F.origin F0)) G _ hx)) end.
 pose proof (mv _ state) as ss;rewrite ArithmeticFusedZeroFrameActions.state_ren in ss.
 pose proof (mv _ h) as hh;rewrite support_ren in hh.
 eapply (entry _ (F.up_family 2 F0) (fun j=>up 2 (v j)) (up_parameters 2 K) (up 2 b) (up 2 k) (up 2 C) (Var 1) (Var 0));[exact (V.ready_at _ _ _ mv _ ready)|exact hh|exact ss|apply under,here|apply here].
Defined.
End ArithmeticFusedIndexedFormation.
Print Assumptions ArithmeticFusedIndexedFormation.environment.
