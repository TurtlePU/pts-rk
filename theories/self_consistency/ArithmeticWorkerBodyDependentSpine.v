(** Substitute an arbitrary normal function for x in x ((weaken g) p), where g is atomic and p is an entire internally computed x-spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryFunctionality
 ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticFusedIdentityLimit
 ArithmeticRawSingleSubstitution ArithmeticSubstitutionModelRecovery ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier
 ArithmeticNormalEnvironmentBounds ArithmeticTermTowerBounds ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticScopeCarrier ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticJointApplicationBounds ArithmeticFusedZeroReplaySyntax
 ArithmeticFusedZeroReplay ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticWorkerBodyAtomicSubstitution
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySiblingOrigin ArithmeticOriginalModelExistence
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodyRigidApplication ArithmeticWorkerBodySpineObservation ArithmeticWorkerBodySpineOrigin ArithmeticHereditaryFunctionSubstitution ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant ArithmeticWorkerBodySpineTrace ArithmeticWorkerBodyRows ArithmeticProductComparison ArithmeticWorkerBodySpineStep ArithmeticWorkerBodyAtomicApplication ArithmeticWorkerBodyFunctionalArgument ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticBoundedBlockSubstitution ArithmeticBoundedBlockWitnesses ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticTreeCodes ArithmeticContextInsertionSyntax ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticNumeralDeductions.

Module ArithmeticWorkerBodyDependentSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.

Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Local Ltac select p:=ArithmeticWorkerBodyRankOneResult.select_from p.
Local Ltac pair_bounds:=first [assumption|apply reflexive|apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[pair_bounds|pair_bounds]].

Import ArithmeticWorkerBodyFunctionalRoom.ArithmeticWorkerBodyFunctionalRoom ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.

Import ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.

Import ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticWorkerBodySpineStep.ArithmeticWorkerBodySpineStep
 ArithmeticWorkerBodyWeakField.ArithmeticWorkerBodyWeakField.

Import ArithmeticWorkerBodySpineTrace.ArithmeticWorkerBodySpineTrace.
Local Abbreviation ren g:= (map_inputs (rename_term g)).
Local Abbreviation sub g:= (map_inputs (subst_term g)).

Import ArithmeticWorkerBodySpineOrigin.ArithmeticWorkerBodySpineOrigin.

Import ArithmeticWorkerBodyRigidApplication.ArithmeticWorkerBodyRigidApplication.
Definition outer g h:=binary TApp variable (binary TApp g h).
Lemma outer_rename g h f:rename_term f (outer g h)=outer (rename_term f g) (rename_term f h).
Proof. unfold outer;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition source P z j p w g gh:=And (setup P) (And (digitF (tower P) (base P) (origin P) z)
 (And (Le (ArithmeticTowerFixedIteration.advance 489 (position P j)) (height P))
 (And (seed P z) (And (plan P z j) (And (entry P j p w) (And (Le (outer gh p) w)
 (And (Le gh z) (And (Le g z) (And (scoped (kernel P) (Succ (depth P)) gh)
 (And (shift (kernel P) g gh) (seen false (kernel P) (depth P) g))))))))))).
Lemma source_rename P z j p w g gh f:rename_formula f (source P z j p w g gh)=source (ren f P) (rename_term f z) (rename_term f j)
 (rename_term f p) (rename_term f w) (rename_term f g) (rename_term f gh).
Proof. unfold source,scoped,shift,seen;cbn [rename_formula];rewrite setup_rename,bounded_digit_rename,ArithmeticTowerFixedIteration.advance_rename,
 position_rename,ArithmeticWorkerBodySpineObservation.seed_rename,plan_rename,entry_rename,outer_rename,!fact_rename;reflexivity. Qed.
Definition earlier G P z j p w g gh (H:derives G (source P z j p w g gh)):derives G (range P z j).
Proof. apply and_intro;[select H|apply and_intro;[select H|]].
 eapply transitive with (t:=ArithmeticTowerFixedIteration.advance 489 (position P j));[|select H].
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticNumeralDeductions.order;lia]].
Defined.
Definition allocated G P z j p w g gh (H:derives G (source P z j p w g gh)):derives G (Le (iterate 489 w) (bound P)).
Proof.
 assert (S0:derives G (setup P)) by (select H).
 assert (D:derives G (entry P j p w)) by (select H).
 assert (J:derives G (Le (ArithmeticTowerFixedIteration.advance 489 (position P j)) (height P))) by (select H).
 assert (seg:derives G (segment (height P) (ceiling P) (base P) (tower P))) by (select S0).
 assert (cap:derives G (Le (ceiling P) (bound P))) by (select S0).
 pose proof (node_digits _ _ _ _ _ (segment_node _ _ _ _ _ _ seg J)) as EX.
 pose proof (renaming _ _ S seg) as PS;rewrite segment_rename in PS.
 pose proof (renaming _ _ S (and_right _ _ _ D)) as PW;rewrite bounded_digit_rename,position_rename in PW.
 pose proof (renaming _ _ S J) as PJ;cbn [rename_formula] in PJ;rewrite ArithmeticTowerFixedIteration.advance_rename,position_rename in PJ.
 pose proof (renaming _ _ S cap) as PC;cbn [rename_formula] in PC.
 eapply ex_elim;[exact EX|];unfold shift_formula;cbn [rename_formula];rewrite iterate_rename.
 match goal with |-derives (?K::?C) _=>pose proof (and_left _ _ _ (here C K)) as B;pose proof (and_right _ _ _ (here C K)) as V end.
 eapply left_equality;[eapply (ArithmeticTowerFixedIteration.repeated 489);[apply under;exact PS|apply under;exact PJ| |apply under;exact PW]|eapply transitive;[exact B|apply under;exact PC]].
 unfold shift_term;rewrite <-position_rename,<-ArithmeticTowerFixedIteration.advance_rename;exact V.
Defined.
Definition projection G P i p w (mark0:derives G (mark P i)) (D:derives G (entry P i p w)):
 derives G (state (kernel P) w (rank P) (depth P) (environment P) p).
Proof. pose proof (push 2 (bound P) G _ D) as PD;unfold raise in PD;rewrite entry_rename in PD.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (bound P));[|exact mark0].
 unfold raise;rewrite state_rename;unfold environment;rewrite ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (here C F)) as X;pose proof (and_right _ _ _ (here C F)) as val end.
 eapply (move _ (lifted 2 P) (Var 0) (up 2 w) (Var 1) (up 2 p));[| |exact val].
 - eapply digit_unique;[eapply and_left;exact X|eapply and_left;apply under;exact PD].
 - eapply left_equality;[eapply digit_unique;[eapply and_right;apply under;exact PD|eapply and_right;exact X]|apply reflexive].
Defined.
Definition supplies P p w gh:=And
 (And (Le (Succ (rank P)) w) (And (Le (depth P) w) (And (Le (environment P) (large w))
    (And (Le variable w) (And (Le gh w) (Le p w))))))
 (And (term_packet true (kernel P) w (rank P) (depth P) (environment P) variable)
     (And (term_packet false (kernel P) w (rank P) (depth P) (environment P) gh)
          (term_packet true (kernel P) w (rank P) (depth P) (environment P) p))).
Definition prepare G P z j p w g gh (H:derives G (source P z j p w g gh)):derives G (supplies P p w gh).
Proof.
 pose proof (earlier _ _ _ _ _ _ _ _ H) as R.
 assert (S0:derives G (setup P)) by (select H).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 assert (seeded:derives G (seed P z)) by (select H).
 assert (D:derives G (entry P j p w)) by (select H).
 pose proof (start_digit _ _ _ _ R) as first.
 pose proof (reserve_at _ P Zero z S0 first (within _ P z j Zero R (zero _ _))) as room.
 pose proof (ArithmeticWorkerBodyAtomicPrice.price _ (kernel P) z room) as reserve_room.
 assert (initentry:derives G (entry P Zero variable z)) by (apply and_intro;[select seeded|exact first]).
 pose proof (projection _ P Zero variable z (initial _ _ _ _ R seeded) initentry) as first_state.
 pose proof (at_observation _ P z j p w R seeded ltac:(select H) D) as last_state.
 assert (ZW:derives G (Le z w)) by
 (eapply (ArithmeticWorkerBodyRows.at_offset G (height P) (ceiling P) (base P) (tower P) (origin P) z
 (Mul (ArithmeticTreeCodes.numeral 24) j) w);[select S0|select R|exact (at_index _ _ _ _ _ R (reflexive _ _))|eapply and_right;exact D]).
 assert (rigid:derives G (ArithmeticWorkerBodyWeakField.data (kernel P) z (Succ (rank P)) (depth P) gh (actual P) g (prefix_identity P))).
 { unfold ArithmeticWorkerBodyWeakField.data;apply and_intro;[exact M|apply and_intro;[exact reserve_room|]].
   assert (NG:derives G (seen true (kernel P) (depth P) g)) by (eapply ArithmeticWorkerBodyAtomicFields.promote;[exact M|select H]).
   repeat first [assumption|select H|select seeded|select S0|apply and_intro]. }
 assert (upper:derives G (Le (outer gh p) w)) by (select H).
 assert (outer_app:derives G (Le (binary TApp gh p) w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;
 exact (ArithmeticBinaryConstructors.second_bound G TApp variable (binary TApp gh p))|exact upper]).
 apply and_intro;[|apply and_intro;[|apply and_intro;[|exact last_state]]].
 - do 2 (apply and_intro;[eapply transitive with (t:=z);[select seeded|exact ZW]|]).
   apply and_intro;[apply ArithmeticWorkerBodyFunctionalRoom.environment;[eapply transitive;[select seeded|eapply ArithmeticElementaryIdentityExport.limit_monotone;exact ZW]|eapply transitive;[select seeded|exact ZW]]|].
   apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.first_bound G TApp variable (binary TApp gh p))|exact upper]|].
   apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.first_bound G TApp gh p)|exact outer_app]|
                    eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G TApp gh p)|exact outer_app]].
 - exact (enlarge _ true (kernel P) z w (rank P) (depth P) (environment P) variable ZW first_state).
 - eapply (place _ false _ _ _ _ _ _ g);apply and_intro;[eapply transitive with (t:=z);[select H|exact ZW]|apply and_intro;[exact (ArithmeticWorkerBodyWeakField.weak _ _ _ _ _ _ _ _ _ rigid)|select H]].
Defined.

Definition run G P z j p w g gh (H:derives G (source P z j p w g gh)):
 derives G (state (kernel P) (iterate 47 w) (rank P) (depth P) (environment P) (outer gh p)).
Proof.
 assert (S0:derives G (setup P)) by (select H).
 pose proof (prepare _ _ _ _ _ _ _ _ H) as D.
 eapply (fusion _ (kernel P) w (rank P) (depth P) (environment P) variable gh p);
 [exact (allocated _ _ _ _ _ _ _ _ H)|select S0|select D|select D|select D|select D].
Defined.

Definition family P z c k:=And (Le c z) (And (Le k z) (And (scoped (kernel P) (Succ (depth P)) k)
 (And (shift (kernel P) c k) (seen false (kernel P) (depth P) c)))).
Definition classifier k gh p:=binary TApp k (binary TApp gh p).
Lemma family_rename P z c k f:rename_formula f (family P z c k)=family (ren f P) (rename_term f z) (rename_term f c) (rename_term f k).
Proof. unfold family,scoped,shift,seen;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma classifier_rename k gh p f:rename_term f (classifier k gh p)=classifier (rename_term f k) (rename_term f gh) (rename_term f p).
Proof. unfold classifier;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition as_normal G N w r n E t (M:derives G (conditions N)) (P:derives G (term_packet false N w r n E t)):
 derives G (term_packet true N w r n E t).
Proof. pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact P|];unfold shift_formula;rewrite packet_rename.
 eapply (place _ true _ _ _ _ _ _ (Var 0)).
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as V end.
 apply and_intro;[eapply and_left;exact V|apply and_intro;[eapply and_left;eapply and_right;exact V|]].
 eapply ArithmeticWorkerBodyAtomicFields.promote;[relax PM|eapply and_right;eapply and_right;exact V]. Defined.
Definition first_width G P z j p w (R:derives G (range P z j)) (D:derives G (entry P j p w)):derives G (Le z w).
Proof. assert (S0:derives G (setup P)) by (select R).
 eapply (ArithmeticWorkerBodyRows.at_offset G (height P) (ceiling P) (base P) (tower P) (origin P) z
 (Mul (ArithmeticTreeCodes.numeral 24) j) w);[select S0|select R|exact (at_index _ _ _ _ _ R (reflexive _ _))|eapply and_right;exact D]. Defined.
Definition family_root G P z j p w g gh c k (H:derives G (source P z j p w g gh)) (K:derives G (family P z c k)):
 derives G (term_packet false (kernel P) w (rank P) (depth P) (environment P) k).
Proof.
 pose proof (earlier _ _ _ _ _ _ _ _ H) as R.
 assert (S0:derives G (setup P)) by (select H).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 assert (seeded:derives G (seed P z)) by (select H).
 pose proof (reserve_at _ P Zero z S0 (start_digit _ _ _ _ R) (within _ P z j Zero R (zero _ _))) as room.
 pose proof (ArithmeticWorkerBodyAtomicPrice.price _ (kernel P) z room) as reserve_room.
 pose proof (first_width G P z j p w R ltac:(select H)) as ZW.
 assert (normal_c:derives G (seen true (kernel P) (depth P) c)) by (eapply ArithmeticWorkerBodyAtomicFields.promote;[exact M|select K]).
 assert (data:derives G (ArithmeticWorkerBodyWeakField.data (kernel P) z (Succ (rank P)) (depth P) k (actual P) c (prefix_identity P))).
 { unfold ArithmeticWorkerBodyWeakField.data;apply and_intro;[exact M|apply and_intro;[exact reserve_room|]].
   repeat first [assumption|select K|select seeded|select S0|apply and_intro]. }
 eapply (place _ false _ _ _ _ _ _ c);apply and_intro;[eapply transitive with (t:=z);[select K|exact ZW]|apply and_intro;
 [exact (ArithmeticWorkerBodyWeakField.weak _ _ _ _ _ _ _ _ _ data)|select K]].
Defined.
Definition classify G P z j p w g gh c k (H:derives G (source P z j p w g gh)) (K:derives G (family P z c k)):
 derives G (term_packet false (kernel P) (iterate 46 w) (rank P) (depth P) (environment P) (classifier k gh p)).
Proof.
 assert (S0:derives G (setup P)) by (select H).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 pose proof (first_width G P z j p w (earlier _ _ _ _ _ _ _ _ H) ltac:(select H)) as ZW.
 pose proof (prepare _ _ _ _ _ _ _ _ H) as D.
 pose proof (and_left _ _ _ D) as bounds.
 pose proof (allocated _ _ _ _ _ _ _ _ H) as room.
 assert (first:derives G (space (kernel P) w (rank P) (depth P) (environment P) gh p)).
 { unfold space;apply and_intro;[exact M|apply and_intro;[|repeat first [select bounds|apply and_intro]]].
   eapply transitive with (t:=iterate 489 w);[apply height_monotone;lia|exact room]. }
 pose proof (node _ false _ _ _ _ _ _ _ first ltac:(select D) ltac:(select D)) as inner.
 assert (second:derives G (space (kernel P) (iterate 23 w) (rank P) (depth P) (environment P) k (binary TApp gh p))).
 { unfold space;apply and_intro;[exact M|apply and_intro;[rewrite <-iterate_add;exact room|]].
   do 2 (apply and_intro;[eapply transitive with (t:=w);[select bounds|apply increasing]|]).
   apply and_intro;[eapply transitive with (t:=z);[select K|eapply transitive;[exact ZW|apply increasing]]|].
   apply and_intro;[apply ArithmeticWorkerBodyPairPrice.application;select bounds|].
   eapply transitive with (t:=large w);[select bounds|apply monotone,increasing]. }
 change (derives G (term_packet false (kernel P) (iterate (23+23) w) (rank P) (depth P) (environment P) (classifier k gh p))).
 rewrite iterate_add;eapply (node _ false _ _ _ _ _ _ _ second).
 - eapply (enlarge _ false _ w);[apply increasing|exact (family_root _ _ _ _ _ _ _ _ _ _ H K)].
 - exact (as_normal _ (kernel P) (iterate 23 w) (rank P) (depth P) (environment P) (binary TApp gh p) M inner).
Defined.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition matched G P z j p w g gh c k D ann x A (H:derives G (source P z j p w g gh)) (K:derives G (family P z c k))
 (packet:derives G (ArithmeticFusedWorkerStep.value (kernel P) (Succ (rank P)) (depth P) D ann (outer gh p) (classifier k gh p) (actual P) x A)):
 derives G (And (Le x (iterate 47 w)) (Le A (iterate 46 w))).
Proof.
 pose proof (earlier _ _ _ _ _ _ _ _ H) as R.
 assert (S0:derives G (setup P)) by (select H).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 assert (seeded:derives G (seed P z)) by (select H).
 pose proof (reserve_at _ P Zero z S0 (start_digit _ _ _ _ R) (within _ P z j Zero R (zero _ _))) as room.
 assert (nL:derives G (Le (depth P) (large z))) by (apply current;select seeded).
 assert (uL:derives G (Le (actual P) (large z))) by (apply current;select seeded).
 assert (eL:derives G (Le (environment P) (large z))) by (apply ArithmeticWorkerBodyFunctionalRoom.environment;select seeded).
 assert (push0:derives G (ArithmeticWorkerBodySpineObservation.push_fact (kernel P) (depth P) (actual P) (environment P))).
 { eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ M)|select S0|fit G (kernel P) z room]. }
 apply and_intro.
 - eapply ArithmeticWorkerBodySpineObservation.read_value;[exact M|exact push0|eapply and_left;exact packet|exact (run _ _ _ _ _ _ _ _ H)].
 - eapply ArithmeticWorkerBodySpineObservation.read_value;[exact M|exact push0|eapply and_left;eapply and_right;exact packet|].
   eapply as_normal;[exact M|exact (classify _ _ _ _ _ _ _ _ _ _ H K)].
Defined.
Definition generated G P z j p w g gh c k D ann B F A (H:derives G (source P z j p w g gh)) (K:derives G (family P z c k))
 (packet:derives G (ArithmeticFusedWorkerStep.completed (kernel P) B (Succ (rank P)) (depth P) D ann (outer gh p) (classifier k gh p) (actual P)))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table (kernel P)) (Succ (worker_bound (kernel P))) ArithmeticHereditaryProgram.Apply
 [Succ (Succ (rank P));depth P;binary TLam ann (outer gh p);actual P;F]))
 (type:derives G (typing (kernel P) (depth P) D F A)):
 derives G (And (Le F (iterate 47 w)) (Le A (iterate 46 w))).
Proof.
 assert (S0:derives G (setup P)) by (select H).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite source_rename in PH.
 pose proof (push 2 B G _ K) as PK;unfold raise in PK;rewrite family_rename in PK.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ app) as PA;unfold raise in PA;rewrite ArithmeticHereditaryFacts.fact_rename in PA;cbn [map rename_term] in PA;
 rewrite ArithmeticBinaryConstructors.binary_rename,outer_rename in PA.
 pose proof (push 2 B G _ type) as PY;unfold raise in PY;rewrite typing_rename in PY.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact packet].
 unfold raise;cbn [rename_formula];rewrite !iterate_rename.
 match goal with |-derives (?Q::?Ctx) _=>
 pose proof (here Ctx Q) as V;
 change (derives (Q::Ctx) (ArithmeticFusedWorkerStep.value (up_parameters 2 (kernel P)) (Succ (up 2 (rank P))) (up 2 (depth P)) (up 2 D)
 (up 2 ann) (up 2 (outer gh p)) (up 2 (classifier k gh p)) (up 2 (actual P)) (Var 1) (Var 0))) in V;
 unfold up in V;rewrite outer_rename,classifier_rename in V;
 pose proof (matched _ (lifted 2 P) (up 2 z) (up 2 j) (up 2 p) (up 2 w) (up 2 g) (up 2 gh) (up 2 c) (up 2 k) (up 2 D) (up 2 ann)
 (Var 1) (Var 0) (under _ _ _ PH) (under _ _ _ PK) V) as actual_pair;
 pose proof (ArithmeticWorkerBodyRankOneOrigin.observed _ (up_parameters 2 (kernel P)) (Succ (up 2 (rank P))) (up 2 (depth P)) (up 2 D)
 (up 2 ann) (outer (up 2 gh) (up 2 p)) (classifier (up 2 k) (up 2 gh) (up 2 p)) (up 2 (actual P))
 (Var 1) (Var 0) (up 2 F) (up 2 A) (under _ _ _ PM) V (under _ _ _ PA) (under _ _ _ PY)) as same end.
 apply and_intro;[eapply left_equality;[eapply and_left;exact same|eapply and_left;exact actual_pair]|
 eapply left_equality;[eapply and_right;exact same|eapply and_right;exact actual_pair]].
Defined.

End ArithmeticWorkerBodyDependentSpine.
Print Assumptions ArithmeticWorkerBodyDependentSpine.run.
Print Assumptions ArithmeticWorkerBodyDependentSpine.classify.
Print Assumptions ArithmeticWorkerBodyDependentSpine.generated.
