(** Input-only description of a finite array of literal applicative prefixes, indexed by actual digits of one supplied tower. *)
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
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodySpineStep ArithmeticWorkerBodyAtomicApplication ArithmeticWorkerBodyFunctionalArgument ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticBoundedBlockSubstitution ArithmeticBoundedBlockWitnesses ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticTreeCodes ArithmeticContextInsertionSyntax ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticNumeralDeductions.

Module ArithmeticWorkerBodySpineTrace.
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
Record inputs:=SpineInputs {kernel:parameters; rank:term; depth:term; prefix_identity:term; actual:term;
 source_codes:term; source_base:term; height:term; ceiling:term; base:term; tower:term; origin:term}.
Definition map_inputs f P:=SpineInputs (map_parameters f (kernel P)) (f (rank P)) (f (depth P)) (f (prefix_identity P))
 (f (actual P)) (f (source_codes P)) (f (source_base P)) (f (height P)) (f (ceiling P)) (f (base P)) (f (tower P)) (f (origin P)).
Local Abbreviation ren g:= (map_inputs (rename_term g)).
Local Abbreviation sub g:= (map_inputs (subst_term g)).
Definition lifted j:=ren (fun i=>j+i).
Definition bound P:=worker_bound (kernel P).
Definition environment P:=binary GExtend (prefix_identity P) (actual P).
Definition position P i:=Add (origin P) (Mul (ArithmeticTreeCodes.numeral 24) i).
Definition entry P i p w:=And (digitF (source_codes P) (source_base P) i p) (digitF (tower P) (base P) (position P i) w).
Definition value P i p w:=And (entry P i p w) (state (kernel P) w (rank P) (depth P) (environment P) p).
Definition mark P i:=exists_block 2 (bound P) (value (lifted 2 P) (up 2 i) (Var 1) (Var 0)).
Definition setup P:=And (conditions (kernel P)) (And (segment (height P) (ceiling P) (base P) (tower P)) (And (Le (ceiling P) (bound P))
 (And (scoped (kernel P) (depth P) (actual P)) (And (identity (kernel P) (depth P) (prefix_identity P))
 (envscope (kernel P) (depth P) (prefix_identity P)))))).
Definition local P w p h a:=And (Le (Succ (rank P)) w) (And (Le (depth P) w) (And (Le (actual P) w) (And (Le (prefix_identity P) (identity_limit w))
 (And (Le p w) (And (Le h w) (And (Le a w) (And (scoped (kernel P) (Succ (depth P)) h)
 (And (shift (kernel P) a h) (seen false (kernel P) (depth P) a))))))))).
Definition edge P i p w h a v:=And (entry P i p w) (And (entry P (Succ i) (binary TApp p h) v)
 (And (local P w p h a) (Le (ArithmeticTowerFixedIteration.advance 466 (position P i)) (height P)))).
Definition next P i:=exists_block 5 (bound P) (edge (lifted 5 P) (up 5 i) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Local Ltac unpack := cbn [bound map_inputs kernel rank depth prefix_identity actual source_codes source_base height ceiling base tower origin].
Lemma position_rename P i g:rename_term g (position P i)=position (ren g P) (rename_term g i).
Proof. unfold position;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma position_subst P i g:subst_term g (position P i)=position (sub g P) (subst_term g i).
Proof. unfold position;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma entry_rename P i p w g:rename_formula g (entry P i p w)=entry (ren g P) (rename_term g i) (rename_term g p) (rename_term g w).
Proof. unfold entry;cbn [rename_formula];rewrite !bounded_digit_rename,position_rename;reflexivity. Qed.
Lemma entry_subst P i p w g:subst_formula g (entry P i p w)=entry (sub g P) (subst_term g i) (subst_term g p) (subst_term g w).
Proof. unfold entry;cbn [subst_formula];rewrite !bounded_digit_subst,position_subst;reflexivity. Qed.
Lemma value_rename P i p w g:rename_formula g (value P i p w)=value (ren g P) (rename_term g i) (rename_term g p) (rename_term g w).
Proof. unfold value,environment;cbn [rename_formula];rewrite entry_rename,state_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma value_subst P i p w g:subst_formula g (value P i p w)=value (sub g P) (subst_term g i) (subst_term g p) (subst_term g w).
Proof. unfold value,environment;cbn [subst_formula];rewrite entry_subst,state_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma value_bounded P i p w:bounded (value P i p w).
Proof. unfold value,entry;apply bounded_and;[apply bounded_and;apply digit_bounded|apply state_bounded]. Qed.
Lemma map_lift_rename P g k:ren (ArithmeticClauseRenaming.lift_many k g) (lifted k P)=lifted k (ren g P).
Proof. destruct P;unfold lifted,map_inputs;cbn [kernel rank depth prefix_identity actual source_codes source_base height ceiling base tower origin];
 f_equal;first [apply up_parameters_rename|apply ArithmeticBoundedClauseSyntax.up_rename]. Qed.
Lemma map_lift_subst P s k:sub (ArithmeticGroundHornSyntax.lifts k s) (lifted k P)=lifted k (sub s P).
Proof. destruct P;unfold lifted,map_inputs;cbn [kernel rank depth prefix_identity actual source_codes source_base height ceiling base tower origin];
 f_equal;first [apply up_parameters_subst|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma mark_rename P i g:rename_formula g (mark P i)=mark (ren g P) (rename_term g i).
Proof. unfold mark;rewrite ArithmeticBoundedClauseSyntax.block_rename,value_rename,map_lift_rename,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma mark_subst P i s:subst_formula s (mark P i)=mark (sub s P) (subst_term s i).
Proof. unfold mark;rewrite ArithmeticGroundHornSyntax.block_subst,value_subst,map_lift_subst,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma mark_bounded P i:bounded (mark P i).
Proof. unfold mark;apply exists_bounded,value_bounded. Qed.

Lemma map_assign P a k:sub (ArithmeticLocalAssignments.assign k a) (lifted k P)=P.
Proof. destruct P;unfold lifted,map_inputs;cbn [kernel rank depth prefix_identity actual source_codes source_base height ceiling base tower origin];
 f_equal;first [apply parameters_assign|apply ArithmeticLocalAssignments.assign_up]. Qed.
Lemma setup_rename P g:rename_formula g (setup P)=setup (ren g P).
Proof. unfold setup,scoped,identity,envscope;cbn [rename_formula];rewrite conditions_rename,segment_rename,
 fact_rename,!ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma local_rename P w p h a g:rename_formula g (local P w p h a)=
 local (ren g P) (rename_term g w) (rename_term g p) (rename_term g h) (rename_term g a).
Proof. unfold local,scoped,shift,seen;cbn [rename_formula rename_term];rewrite id_rename,!fact_rename;reflexivity. Qed.
Lemma edge_rename P i p w h a v g:rename_formula g (edge P i p w h a v)=
 edge (ren g P) (rename_term g i) (rename_term g p) (rename_term g w) (rename_term g h) (rename_term g a) (rename_term g v).
Proof. unfold edge;cbn [rename_formula];rewrite !entry_rename,local_rename,ArithmeticTowerFixedIteration.advance_rename,position_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma next_rename P i g:rename_formula g (next P i)=next (ren g P) (rename_term g i).
Proof. unfold next;rewrite ArithmeticBoundedClauseSyntax.block_rename,edge_rename,map_lift_rename,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition witness G P i p w (PF:derives G (Le p (bound P))) (WF:derives G (Le w (bound P))) (V:derives G (value P i p w)):
 derives G (mark P i).
Proof. unfold mark;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>w|_=>p end)).
 - intros [|[|j]] H;try lia;assumption.
 - rewrite value_subst,map_assign,ArithmeticLocalAssignments.assign_up;exact V.
Defined.
Definition position_next G P i:derives G (Eq (position P (Succ i)) (ArithmeticTowerFixedIteration.advance 24 (position P i))).
Proof. eapply transitivity;[|apply symmetry,ArithmeticTowerFixedIteration.advance_add]. unfold position.
 eapply transitivity;[apply addition;[apply eq_reflexivity|apply arithmetic,multiplication_successor]|apply symmetry,ArithmeticAdditionAssociativity.associative]. Defined.
Definition grow G P i w v (S:derives G (setup P)) (W:derives G (digitF (tower P) (base P) (position P i) w))
 (V:derives G (digitF (tower P) (base P) (position P (Succ i)) v))
 (J:derives G (Le (ArithmeticTowerFixedIteration.advance 466 (position P i)) (height P))):derives G (Eq (iterate 24 w) v).
Proof. apply symmetry;eapply (ArithmeticTowerFixedIteration.repeated 24);[select S| | |exact W].
 - eapply transitive;[|exact J]. change (derives G (Le (ArithmeticTowerFixedIteration.advance 24 (position P i))
   (ArithmeticTowerFixedIteration.advance (442+24) (position P i)))).
   eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
   eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticNumeralDeductions.order;lia]].
 - eapply digit_index;[apply position_next|exact V].
Defined.
Definition reserve_at G P i w (S:derives G (setup P)) (W:derives G (digitF (tower P) (base P) (position P i) w))
 (J:derives G (Le (ArithmeticTowerFixedIteration.advance 466 (position P i)) (height P))):
 derives G (Le (iterate 466 w) (bound P)).
Proof.
 assert (seg:derives G (segment (height P) (ceiling P) (base P) (tower P))) by (select S).
 assert (cap:derives G (Le (ceiling P) (bound P))) by (select S).
 pose proof (node_digits _ _ _ _ _ (segment_node _ _ _ _ _ _ seg J)) as X.
 pose proof (renaming _ _ Datatypes.S seg) as PS;rewrite segment_rename in PS.
 pose proof (renaming _ _ Datatypes.S W) as PW;rewrite bounded_digit_rename,position_rename in PW.
 pose proof (renaming _ _ Datatypes.S J) as PJ;cbn [rename_formula] in PJ;rewrite ArithmeticTowerFixedIteration.advance_rename,position_rename in PJ.
 pose proof (renaming _ _ Datatypes.S cap) as PC;cbn [rename_formula] in PC.
 eapply ex_elim;[exact X|];unfold shift_formula;cbn [rename_formula];rewrite iterate_rename.
 match goal with |-derives (?K::?C) _=>pose proof (and_left _ _ _ (here C K)) as B;pose proof (and_right _ _ _ (here C K)) as D end.
 eapply left_equality;[eapply (ArithmeticTowerFixedIteration.repeated 466);[apply under;exact PS|apply under;exact PJ| |apply under;exact PW]|eapply transitive;[exact B|apply under;exact PC]].
 unfold shift_term;rewrite <-position_rename,<-ArithmeticTowerFixedIteration.advance_rename;exact D.
Defined.

Definition move G P w v p q (E:derives G (Eq p q)) (B:derives G (Le w v))
 (H:derives G (state (kernel P) w (rank P) (depth P) (environment P) p)):
 derives G (state (kernel P) v (rank P) (depth P) (environment P) q).
Proof. pose proof (renaming _ _ S E) as PE;cbn [rename_formula] in PE.
 pose proof (renaming _ _ S B) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite state_rename.
 eapply (put _ _ _ _ _ _ _ (Var 0)).
 - match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (here C F)) as L end.
   eapply transitive;[exact L|apply under;exact PB].
 - match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (and_right _ _ _ (here C F))) as R end.
   eapply ArithmeticFactTransport.transport;[|exact R]. do 3 (split;[apply eq_reflexivity|]);split;[apply under;exact PE|split;[apply eq_reflexivity|exact tt]].
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
Defined.
Definition combine G P i p0 w0 p w h a v (S:derives G (setup P)) (old:derives G (value P i p0 w0))
 (link:derives G (edge P i p w h a v)):derives G (mark P (Succ i)).
Proof.
 assert (oldrow:derives G (entry P i p0 w0)) by (eapply and_left;exact old).
 assert (inputs0:derives G (entry P i p w)) by (select link).
 assert (inputs1:derives G (entry P (Succ i) (binary TApp p h) v)) by (select link).
 assert (local_data:derives G (local P w p h a)) by (select link).
 assert (M:derives G (conditions (kernel P))) by (select S).
 assert (room:derives G (Le (iterate 466 w) (bound P))) by (eapply reserve_at;[exact S|eapply and_right;exact inputs0|select link]).
 pose proof (ArithmeticWorkerBodyAtomicPrice.price G (kernel P) w room) as reserve_room.
 pose proof (ArithmeticWorkerBodyAtomicFields.promote G true (kernel P) (depth P) a M ltac:(select local_data)) as normal_a.
 assert (env:derives G (Le (environment P) (large w))) by (apply ArithmeticWorkerBodyFunctionalRoom.environment;select local_data).
 assert (run:derives G (state (kernel P) w (rank P) (depth P) (environment P) p)).
 { eapply (move _ P w0 w p0 p);[| |eapply and_right;exact old].
   - eapply digit_unique;[eapply and_left;exact oldrow|eapply and_left;exact inputs0].
   - eapply left_equality;[eapply digit_unique;[eapply and_right;exact inputs0|eapply and_right;exact oldrow]|apply reflexive]. }
 assert (cur:derives G (ArithmeticWorkerBodySpineStep.edge (kernel P) w (rank P) (depth P) (environment P) p h a)).
 { unfold ArithmeticWorkerBodySpineStep.edge;apply and_intro;[exact M|apply and_intro;[exact room|]].
   repeat first [assumption|select local_data|apply and_intro]. }
 assert (real:derives G (ArithmeticWorkerBodyWeakField.data (kernel P) w (Succ (rank P)) (depth P) h (actual P) a (prefix_identity P))).
 { unfold ArithmeticWorkerBodyWeakField.data;apply and_intro;[exact M|apply and_intro;[exact reserve_room|]].
   repeat first [assumption|select local_data|select S|apply and_intro]. }
 pose proof (weak_step _ _ _ _ _ _ _ _ _ _ cur real run) as next_state.
 assert (V:derives G (Eq (iterate 24 w) v)) by
 (eapply grow;[exact S|eapply and_right;exact inputs0|eapply and_right;exact inputs1|select link]).
 eapply (witness _ P (Succ i) (binary TApp p h) v).
 - eapply transitive;[apply ArithmeticWorkerBodyPairPrice.application;select local_data|].
   eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room].
 - eapply left_equality;[exact V|eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room]].
 -
 apply and_intro;[exact inputs1|].
 eapply (move _ P (iterate 24 w) v);[apply eq_reflexivity| |exact next_state].
 eapply left_equality;[apply symmetry;exact V|apply reflexive].
Defined.
Definition through G P i p w h a v (S:derives G (setup P)) (old:derives G (mark P i))
 (link:derives G (edge P i p w h a v)):derives G (mark P (Succ i)).
Proof.
 pose proof (push 2 (bound P) G _ S) as PS;unfold raise in PS;rewrite setup_rename in PS.
 pose proof (push 2 (bound P) G _ link) as PL;unfold raise in PL;rewrite edge_rename in PL.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (bound P));[|exact old].
 unfold raise;rewrite mark_rename;cbn [rename_term].
 eapply (combine _ (lifted 2 P) (up 2 i) (Var 1) (Var 0) (up 2 p) (up 2 w) (up 2 h) (up 2 a) (up 2 v));[relax PS|apply here|relax PL].
Defined.
Definition successor G P i (S:derives G (setup P)) (old:derives G (mark P i))
 (L:derives G (next P i)):derives G (mark P (Succ i)).
Proof.
 pose proof (push 5 (bound P) G _ S) as PS;unfold raise in PS;rewrite setup_rename in PS.
 pose proof (push 5 (bound P) G _ old) as PP;unfold raise in PP;rewrite mark_rename in PP.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 5 (bound P));[|exact L].
 unfold raise;rewrite mark_rename;cbn [rename_term].
 eapply (through _ (lifted 5 P) (up 5 i) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[relax PS|relax PP|apply here].
Defined.

Lemma local_subst P w p h a g:subst_formula g (local P w p h a)=
 local (sub g P) (subst_term g w) (subst_term g p) (subst_term g h) (subst_term g a).
Proof. unfold local,identity_limit,scoped,shift,seen;cbn [subst_formula subst_term];rewrite ArithmeticVariableListBounds.limit_subst,!fact_subst;reflexivity. Qed.
Lemma edge_subst P i p w h a v g:subst_formula g (edge P i p w h a v)=
 edge (sub g P) (subst_term g i) (subst_term g p) (subst_term g w) (subst_term g h) (subst_term g a) (subst_term g v).
Proof. unfold edge;cbn [subst_formula];rewrite !entry_subst,local_subst,ArithmeticTowerFixedIteration.advance_subst,position_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma next_sub N i g:subst_formula g (next N i)=next (sub g N) (subst_term g i).
Proof. unfold next;rewrite ArithmeticGroundHornSyntax.block_subst,edge_subst,map_lift_subst,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma map_inst P t:sub (replace_zero t) (ren S P)=P.
Proof. destruct P;unfold map_inputs;cbn [kernel rank depth prefix_identity actual source_codes source_base height ceiling base tower origin];
 f_equal;first [apply parameters_inst|apply instantiate_shift_term]. Qed.
Lemma map_successor P:sub next_subst (ren S P)=ren S P.
Proof. destruct P;unfold map_inputs;cbn [kernel rank depth prefix_identity actual source_codes source_base height ceiling base tower origin];
 f_equal;try apply next_shift. rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. Qed.
Definition schedule P j:=BAll j (Imp (Le (Succ (Var 0)) (shift_term j)) (next (ren S P) (Var 0))).
Lemma schedule_rename P j g:rename_formula g (schedule P j)=schedule (ren g P) (rename_term g j).
Proof. unfold schedule,BAll;cbn [rename_formula rename_term];rewrite !rename_shift,next_rename.
 assert (E:ren (lift_rename g) (ren S P)=ren S (ren g P)) by exact (map_lift_rename P g 1);rewrite E;reflexivity. Qed.
Definition read G P i j (sched:derives G (schedule P j)) (HI:derives G (Le (Succ i) j)):
 derives G (next P i).
Proof. pose proof (all_elim _ _ i sched) as H. unfold inst in H;cbn [subst_formula subst_term replace_zero] in H;
 rewrite !instantiate_shift_term,next_sub,map_inst in H;cbn [subst_term replace_zero] in H.
 eapply imp_elim;[eapply imp_elim;[exact H|apply ArithmeticCallBounds.forget_successor;exact HI]|exact HI]. Defined.
Definition property P j:=Imp (Le (Var 0) (shift_term j)) (mark (ren S P) (Var 0)).
Lemma property_inst P i j:inst i (property P j)=Imp (Le i j) (mark P i).
Proof. unfold inst,property;cbn [subst_formula subst_term replace_zero];rewrite instantiate_shift_term,mark_subst,map_inst;reflexivity. Qed.
Lemma property_bounded P j:bounded (property P j).
Proof. unfold property;apply bounded_imp;[constructor|apply mark_bounded]. Qed.
Lemma property_successor P j:subst_formula next_subst (property P j)=
 Imp (Le (Succ (Var 0)) (shift_term j)) (mark (ren S P) (Succ (Var 0))).
Proof. unfold property;cbn [subst_formula subst_term];rewrite next_shift,mark_subst,map_successor;reflexivity. Qed.
Definition all G P j (S:derives G (setup P)) (initial:derives G (mark P Zero)) (sched:derives G (schedule P j)):
 derives G (All (property P j)).
Proof. apply induct;[apply property_bounded|rewrite property_inst;apply imp_intro,under;exact initial|].
 pose proof (renaming _ _ Datatypes.S S) as PS;rewrite setup_rename in PS.
 pose proof (renaming _ _ Datatypes.S sched) as PT;rewrite schedule_rename in PT.
 apply all_intro,imp_intro;rewrite property_successor;apply imp_intro.
 eapply successor;[relax PS|eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor;apply here]|].
 eapply read;[relax PT|apply here].
Defined.
Definition terminal G P j (S:derives G (setup P)) (initial:derives G (mark P Zero)) (sched:derives G (schedule P j)):
 derives G (mark P j).
Proof. pose proof (all_elim _ _ j (all _ _ _ S initial sched)) as H;rewrite property_inst in H;eapply imp_elim;[exact H|apply reflexive]. Defined.

End ArithmeticWorkerBodySpineTrace.
Print Assumptions ArithmeticWorkerBodySpineTrace.terminal.
