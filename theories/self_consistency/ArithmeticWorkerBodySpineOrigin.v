(** Initialize the entire bounded spine from the index-zero variable and choose its successive output digits from a single end reserve. *)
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
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodySpineTrace ArithmeticWorkerBodyRows ArithmeticProductComparison ArithmeticWorkerBodySpineStep ArithmeticWorkerBodyAtomicApplication ArithmeticWorkerBodyFunctionalArgument ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticBoundedBlockSubstitution ArithmeticBoundedBlockWitnesses ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticTreeCodes ArithmeticContextInsertionSyntax ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticNumeralDeductions.

Module ArithmeticWorkerBodySpineOrigin.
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
Definition range P z j:=And (setup P) (And (digitF (tower P) (base P) (origin P) z)
 (Le (ArithmeticTowerFixedIteration.advance 466 (position P j)) (height P))).
Definition seed P z:=And (digitF (source_codes P) (source_base P) Zero variable)
 (And (Le (Succ (rank P)) z) (And (Le (depth P) z) (And (Le (actual P) z)
 (And (Le (prefix_identity P) (identity_limit z)) (seen true (kernel P) (depth P) (actual P)))))).
Definition literal P z i p h a:=And (digitF (source_codes P) (source_base P) i p)
 (And (digitF (source_codes P) (source_base P) (Succ i) (binary TApp p h)) (local P z p h a)).
Definition item P z i:=exists_block 3 (bound P) (literal (lifted 3 P) (up 3 z) (up 3 i) (Var 2) (Var 1) (Var 0)).
Definition plan P z j:=BAll j (Imp (Le (Succ (Var 0)) (shift_term j)) (item (ren S P) (shift_term z) (Var 0))).
Lemma range_rename P z j g:rename_formula g (range P z j)=range (ren g P) (rename_term g z) (rename_term g j).
Proof. unfold range;cbn [rename_formula];rewrite setup_rename,bounded_digit_rename,ArithmeticTowerFixedIteration.advance_rename,position_rename;reflexivity. Qed.
Lemma literal_rename P z i p h a g:rename_formula g (literal P z i p h a)=literal (ren g P) (rename_term g z) (rename_term g i)
 (rename_term g p) (rename_term g h) (rename_term g a).
Proof. unfold literal;cbn [rename_formula];rewrite !bounded_digit_rename,local_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma literal_subst P z i p h a g:subst_formula g (literal P z i p h a)=literal (sub g P) (subst_term g z) (subst_term g i)
 (subst_term g p) (subst_term g h) (subst_term g a).
Proof. unfold literal;cbn [subst_formula];rewrite !bounded_digit_subst,local_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma item_rename P z i g:rename_formula g (item P z i)=item (ren g P) (rename_term g z) (rename_term g i).
Proof. unfold item;rewrite ArithmeticBoundedClauseSyntax.block_rename,literal_rename,map_lift_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma item_subst P z i g:subst_formula g (item P z i)=item (sub g P) (subst_term g z) (subst_term g i).
Proof. unfold item;rewrite ArithmeticGroundHornSyntax.block_subst,literal_subst,map_lift_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma plan_rename P z j g:rename_formula g (plan P z j)=plan (ren g P) (rename_term g z) (rename_term g j).
Proof. unfold plan,BAll;cbn [rename_formula rename_term];rewrite !rename_shift,item_rename,rename_shift.
 assert (E:ren (lift_rename g) (ren S P)=ren S (ren g P)) by exact (map_lift_rename P g 1);rewrite E;reflexivity. Qed.
Definition item_at G P z i j (sched:derives G (plan P z j)) (HI:derives G (Le (Succ i) j)):
 derives G (item P z i).
Proof. pose proof (all_elim _ _ i sched) as H. unfold inst in H;cbn [subst_formula subst_term replace_zero] in H;
 rewrite !instantiate_shift_term,item_subst,map_inst,instantiate_shift_term in H;cbn [subst_term replace_zero] in H.
 eapply imp_elim;[eapply imp_elim;[exact H|apply ArithmeticCallBounds.forget_successor;exact HI]|exact HI]. Defined.
Definition advance_monotone k :forall G s t,derives G (Le s t)->derives G (Le (ArithmeticTowerFixedIteration.advance k s) (ArithmeticTowerFixedIteration.advance k t)).
Proof. induction k;intros;[assumption|apply ArithmeticSuccessorDeductions.successor_monotone,IHk;assumption]. Defined.
Definition within G P z j i (frame:derives G (range P z j)) (HI:derives G (Le i j)):
 derives G (Le (ArithmeticTowerFixedIteration.advance 466 (position P i)) (height P)).
Proof. eapply transitive with (t:=ArithmeticTowerFixedIteration.advance 466 (position P j));[|select frame].
 apply advance_monotone,ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticProductComparison.monotone;[apply reflexive|exact HI]]. Defined.
Definition at_index G P z i j (frame:derives G (range P z j)) (HI:derives G (Le i j)):
 derives G (Le (position P i) (height P)).
Proof. eapply transitive;[|exact (within _ _ _ _ _ frame HI)]. eapply right_equality;
 [apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition digit_bound G P z i j w (frame:derives G (range P z j)) (HI:derives G (Le i j))
 (D:derives G (digitF (tower P) (base P) (position P i) w)):derives G (Le w (bound P)).
Proof. assert (S0:derives G (setup P)) by (select frame).
 eapply transitive with (t:=ceiling P);[|select S0].
 eapply and_left;eapply node_value;[eapply segment_node;[select S0|exact (at_index _ _ _ _ _ frame HI)]|exact D]. Defined.
Definition position_zero G P:derives G (Eq (position P Zero) (origin P)).
Proof. unfold position;eapply transitivity;[apply addition;[apply eq_reflexivity|apply arithmetic,multiplication_zero]|apply arithmetic,addition_zero]. Defined.
Definition start_digit G P z j (R:derives G (range P z j)):derives G (digitF (tower P) (base P) (position P Zero) z).
Proof. eapply digit_index;[apply symmetry,position_zero|select R]. Defined.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition initial G P z j (R:derives G (range P z j)) (data:derives G (seed P z)):derives G (mark P Zero).
Proof.
 assert (S0:derives G (setup P)) by (select R).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 pose proof (start_digit _ _ _ _ R) as first.
 pose proof (reserve_at _ P Zero z S0 first (within _ P z j Zero R (zero _ _))) as room.
 assert (rL:derives G (Le (Succ (rank P)) (large z))) by (apply current;select data).
 assert (nL:derives G (Le (depth P) (large z))) by (apply current;select data).
 assert (uL:derives G (Le (actual P) (large z))) by (apply current;select data).
 assert (eL:derives G (Le (environment P) (large z))) by (apply ArithmeticWorkerBodyFunctionalRoom.environment;select data).
 assert (vL:derives G (Le variable (large z))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.first_bound G TApp variable Zero)|apply ArithmeticWorkerBodyFunctionalRoom.application,zero]).
 assert (cz:derives G (fact (syntax_table (kernel P)) (Succ (syntax_bound (kernel P))) Natural [Zero;Zero])).
 { eapply ArithmeticNumericConstructors.zero;[exact (original_model _ _ M)|]. eapply transitive;[|exact (syntax_room _ _ M)];fit G (kernel P) z room. }
 assert (get:derives G (ArithmeticHereditaryFacts.fact (worker_table (kernel P)) (Succ (worker_bound (kernel P))) ArithmeticHereditaryProgram.EnvGet [environment P;Zero;actual P])).
 { eapply ArithmeticHereditaryConstructors.get_zero;[exact (worker_model _ _ M)|fit G (kernel P) z room]. }
 eapply (witness _ P Zero variable z).
 - eapply transitive;[exact vL|eapply transitive with (t:=iterate 466 z);[apply height_monotone;lia|exact room]].
 - eapply digit_bound;[exact R|apply zero|exact first].
 - apply and_intro;[apply and_intro;[select data|exact first]|].
   eapply (put _ _ _ _ _ _ _ (actual P));[select data| |select data]. eapply ArithmeticHereditaryConstructors.replace_variable;[exact (worker_model _ _ M)|exact get|exact cz|fit G (kernel P) z room].
Defined.

Definition from_digits G P z j i p h a w v (R:derives G (range P z j)) (HI:derives G (Le (Succ i) j))
 (data:derives G (literal P z i p h a))
 (W:derives G (digitF (tower P) (base P) (position P i) w)) (V:derives G (digitF (tower P) (base P) (position P (Succ i)) v)):
 derives G (next P i).
Proof.
 assert (I0:derives G (Le i j)) by (apply ArithmeticCallBounds.forget_successor;exact HI).
 assert (S0:derives G (setup P)) by (select R).
 assert (D:derives G (local P z p h a)) by (select data).
 assert (ZW:derives G (Le z w)) by (eapply (ArithmeticWorkerBodyRows.at_offset G (height P) (ceiling P) (base P) (tower P) (origin P)
 z (Mul (ArithmeticTreeCodes.numeral 24) i) w);[select S0|select R|exact (at_index _ _ _ _ _ R I0)|exact W]).
 assert (localW:derives G (local P w p h a)).
 { unfold local;apply and_intro;[eapply transitive;[select D|exact ZW]|apply and_intro;[eapply transitive;[select D|exact ZW]|]].
   apply and_intro;[eapply transitive;[select D|exact ZW]|]. apply and_intro;[eapply transitive with (t:=identity_limit z);
         [select D|apply ArithmeticElementaryIdentityExport.limit_monotone;exact ZW]|].
   do 3 (apply and_intro;[eapply transitive;[select D|exact ZW]|]);repeat first [select D|apply and_intro]. }
 pose proof (digit_bound _ _ _ _ _ _ R I0 W) as BW.
 pose proof (digit_bound _ _ _ _ _ _ R HI V) as BV.
 unfold next;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun k=>match k with 0=>v|1=>a|2=>h|3=>w|_=>p end)).
 - intros [|[|[|[|[|k]]]]] H;try lia;cbn;first [exact BW|exact BV|eapply transitive with (t:=w);[select localW|exact BW]].
 - rewrite edge_subst,map_assign,ArithmeticLocalAssignments.assign_up;cbn [subst_term ArithmeticLocalAssignments.assign].
   apply and_intro;[apply and_intro;[select data|exact W]|apply and_intro;[apply and_intro;[select data|exact V]|]].
   apply and_intro;[exact localW|exact (within _ _ _ _ _ R I0)].
Defined.
Definition with_digit G P z j i p h a w (R:derives G (range P z j)) (HI:derives G (Le (Succ i) j))
 (data:derives G (literal P z i p h a)) (W:derives G (digitF (tower P) (base P) (position P i) w)):
 derives G (next P i).
Proof.
 assert (S0:derives G (setup P)) by (select R).
 pose proof (node_digits _ _ _ _ _ (segment_node _ _ _ _ _ _ ltac:(select S0) (at_index _ _ _ _ _ R HI))) as EX.
 pose proof (renaming _ _ S R) as PR;rewrite range_rename in PR.
 pose proof (renaming _ _ S HI) as PI;cbn [rename_formula rename_term] in PI.
 pose proof (renaming _ _ S data) as PD;rewrite literal_rename in PD.
 pose proof (renaming _ _ S W) as PW;rewrite bounded_digit_rename,position_rename in PW.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite next_rename.
 eapply (from_digits _ (ren S P) (shift_term z) (shift_term j) (shift_term i) (shift_term p) (shift_term h) (shift_term a)
 (shift_term w) (Var 0));[relax PR|relax PI|relax PD|relax PW|].
 match goal with |-derives ?C _=>change (derives C (digitF (shift_term (tower P)) (shift_term (base P)) (position (ren S P) (shift_term (Succ i))) (Var 0))) end.
 unfold shift_term;rewrite <-position_rename;match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (here C F)) end.
Defined.
Definition fill G P z j i p h a (R:derives G (range P z j)) (HI:derives G (Le (Succ i) j))
 (data:derives G (literal P z i p h a)):derives G (next P i).
Proof.
 assert (S0:derives G (setup P)) by (select R).
 pose proof (node_digits _ _ _ _ _ (segment_node _ _ _ _ _ _ ltac:(select S0)
 (at_index _ _ _ _ _ R (ArithmeticCallBounds.forget_successor _ _ _ HI)))) as EX.
 pose proof (renaming _ _ S R) as PR;rewrite range_rename in PR.
 pose proof (renaming _ _ S HI) as PI;cbn [rename_formula rename_term] in PI.
 pose proof (renaming _ _ S data) as PD;rewrite literal_rename in PD.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite next_rename.
 eapply (with_digit _ (ren S P) (shift_term z) (shift_term j) (shift_term i) (shift_term p) (shift_term h) (shift_term a) (Var 0));
 [relax PR|relax PI|relax PD|].
 unfold shift_term;rewrite <-position_rename;match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (here C F)) end.
Defined.
Definition materialize G P z j i (R:derives G (range P z j)) (HI:derives G (Le (Succ i) j))
 (data:derives G (item P z i)):derives G (next P i).
Proof.
 pose proof (push 3 (bound P) G _ R) as PR;unfold raise in PR;rewrite range_rename in PR.
 pose proof (push 3 (bound P) G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 (bound P));[|exact data].
 unfold raise;rewrite next_rename.
 eapply (fill _ (lifted 3 P) (up 3 z) (up 3 j) (up 3 i) (Var 2) (Var 1) (Var 0));[relax PR|relax PI|apply here].
Defined.
Definition schedule_from_source G P z j (R:derives G (range P z j)) (D:derives G (plan P z j)):
 derives G (schedule P j).
Proof.
 pose proof (renaming _ _ S R) as PR;rewrite range_rename in PR.
 pose proof (renaming _ _ S D) as PD;rewrite plan_rename in PD.
 apply all_intro,imp_intro,imp_intro.
 eapply materialize;[relax PR|apply here|eapply item_at;[relax PD|apply here]].
Defined.
Definition run G P z j (R:derives G (range P z j)) (base:derives G (seed P z)) (source:derives G (plan P z j)):
 derives G (mark P j).
Proof. eapply terminal;[select R|exact (initial _ _ _ _ R base)|exact (schedule_from_source _ _ _ _ R source)]. Defined.
Definition at_observation G P z j p w (R:derives G (range P z j)) (base:derives G (seed P z))
 (source:derives G (plan P z j)) (D:derives G (entry P j p w)):
 derives G (state (kernel P) w (rank P) (depth P) (environment P) p).
Proof. pose proof (push 2 (bound P) G _ D) as PD;unfold raise in PD;rewrite entry_rename in PD.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (bound P));[|exact (run _ _ _ _ R base source)].
 unfold raise;rewrite state_rename;unfold environment;rewrite ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (here C F)) as X;
 pose proof (and_right _ _ _ (here C F)) as computed end.
 eapply (move _ (lifted 2 P) (Var 0) (up 2 w) (Var 1) (up 2 p));[| |exact computed].
 - eapply digit_unique;[eapply and_left;exact X|eapply and_left;apply under;exact PD].
 - eapply left_equality;[eapply digit_unique;[eapply and_right;apply under;exact PD|eapply and_right;exact X]|apply reflexive].
Defined.

End ArithmeticWorkerBodySpineOrigin.
Print Assumptions ArithmeticWorkerBodySpineOrigin.run.
Print Assumptions ArithmeticWorkerBodySpineOrigin.at_observation.
