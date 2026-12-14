(** The fixed part of a rank drop pays for the actual four-field environment
    limit. The variable part and the remaining worker ranks are accounted for
    in the indices of the supplied tower certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
  ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticMultiplicationLaws
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits
  ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticTowerSyntax
  ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticWorkerBodyRows ArithmeticFusedDataEnvironment
  ArithmeticNormalizedProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.
Module ArithmeticWorkerBodyReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticTowerSyntax.ArithmeticTowerSyntax
  ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration.

Definition stride R:=Add (Add R R) (numeral 313).
Definition jump R i:=advance 313 (Add i (Add R R)).
Definition room R i r:=Add i (Mul (stride R) r).
Lemma jump_rename R i f : rename_term f (jump R i)=jump (rename_term f R) (rename_term f i).
Proof. unfold jump;rewrite advance_rename;reflexivity. Qed.
Lemma jump_subst R i f : subst_term f (jump R i)=jump (subst_term f R) (subst_term f i).
Proof. unfold jump;rewrite advance_subst;reflexivity. Qed.
Lemma room_rename R i r f : rename_term f (room R i r)=room (rename_term f R) (rename_term f i) (rename_term f r).
Proof. unfold room,stride;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma room_subst R i r f : subst_term f (room R i r)=room (subst_term f R) (subst_term f i) (subst_term f r).
Proof. unfold room,stride;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Definition jump_value G R i : derives G (Eq (jump R i) (Add i (stride R))).
Proof. unfold jump,stride;eapply transitivity;[apply advance_add|apply ArithmeticAdditionAssociativity.associative]. Defined.
Definition remaining G R i q : derives G (Eq (room R (jump R i) q) (room R i (Succ q))).
Proof.
 unfold room;eapply transitivity;[apply addition_left,jump_value|].
 eapply transitivity;[apply ArithmeticMultiplicationLaws.permute|].
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right,symmetry;apply arithmetic,multiplication_successor. Defined.
Definition next_room G h R i q (H:derives G (Le (room R i (Succ q)) h)) : derives G (Le (room R (jump R i) q) h).
Proof. eapply left_equality;[apply symmetry,remaining|exact H]. Defined.
Definition same_rank G h R i r : derives G (Imp (Le (room R i r) h) (Le (room R i r) h)).
Proof. apply imp_intro,here. Defined.
Definition index_limit G h R i r (H:derives G (Le (room R i r) h)) : derives G (Le i h).
Proof. eapply transitive;[apply extend_right|exact H]. Defined.

Definition data_height:=height (ArithmeticFusedDataEnvironment.limit (Var 0) (Var 1) (Var 2) (Var 3)).
Lemma exact_data_height : data_height=181.
Proof. vm_compute;reflexivity. Qed.
Definition data G n D A U w (HN:derives G (Le n w)) (HD:derives G (Le D w))
 (HA:derives G (Le A w)) (HU:derives G (Le U w)) :
 derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) (iterate 313 w)).
Proof.
 pose (env:=fun j=>match j with 0=>n|1=>D|2=>A|_=>U end).
 assert (E:forall j,derives G (Le (env j) w)) by (intros [|[|[|j]]];assumption).
 pose proof (expression_bound (ArithmeticFusedDataEnvironment.limit (Var 0) (Var 1) (Var 2) (Var 3)) G env w E) as B.
 rewrite ArithmeticFusedDataEnvironment.limit_subst in B;change (derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) (iterate data_height w))) in B.
 eapply transitive;[exact B|apply height_monotone;rewrite exact_data_height;lia]. Defined.

Definition grow G h M b T R i w v X (HS:derives G (segment h M b T))
 (HJ:derives G (Le (jump R i) h)) (DW:derives G (digitF T b i w)) (DV:derives G (digitF T b (jump R i) v))
 (BX:derives G (Le X (iterate 313 w))) : derives G (Le X v).
Proof.
 pose (mid:=Add i (Add R R)).
 assert (HM:derives G (Le mid h)).
 { eapply transitive;[|exact HJ];eapply right_equality;[apply symmetry,advance_add|apply extend_right]. }
 pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
 pose proof (renaming _ _ S HJ) as PJ;cbn [rename_formula] in PJ;rewrite jump_rename in PJ.
 pose proof (renaming _ _ S DW) as PW;rewrite bounded_digit_rename in PW.
 pose proof (renaming _ _ S DV) as PV;rewrite bounded_digit_rename,jump_rename in PV.
 pose proof (renaming _ _ S BX) as PX;cbn [rename_formula] in PX;rewrite iterate_rename in PX.
 pose proof (renaming _ _ S HM) as PM;unfold mid in PM;cbn [rename_formula rename_term] in PM.
 eapply ex_elim;[exact (node_digits G T b M mid (segment_node G h M b T mid HS HM))|].
 unfold shift_formula;cbn [rename_formula].
 eapply transitive;[apply under;exact PX|].
 eapply right_equality;[apply symmetry;eapply (repeated 313);[apply under;exact PS|apply under;exact PJ|apply under;exact PV|
 eapply and_right;apply here]|].
 apply monotone;eapply ArithmeticWorkerBodyRows.at_offset;[apply under;exact PS|apply under;exact PW|apply under;exact PM|eapply and_right;apply here]. Defined.

Definition selection h T b R i q n D A U v:=And (digitF T b (jump R i) v)
 (And (Le (ArithmeticFusedDataEnvironment.limit n D A U) v) (Le (room R (jump R i) q) h)).
Lemma selection_bounded h T b R i q n D A U v : bounded (selection h T b R i q n D A U v).
Proof. unfold selection;apply bounded_and;[apply digit_bounded|repeat constructor]. Qed.
Lemma selection_rename h T b R i q n D A U v f : rename_formula f (selection h T b R i q n D A U v)=
 selection (rename_term f h) (rename_term f T) (rename_term f b) (rename_term f R) (rename_term f i) (rename_term f q)
 (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f U) (rename_term f v).
Proof. unfold selection;cbn [rename_formula];rewrite bounded_digit_rename,room_rename,!jump_rename,ArithmeticFusedDataEnvironment.limit_rename;reflexivity. Qed.
Lemma selection_subst h T b R i q n D A U v f : subst_formula f (selection h T b R i q n D A U v)=
 selection (subst_term f h) (subst_term f T) (subst_term f b) (subst_term f R) (subst_term f i) (subst_term f q)
 (subst_term f n) (subst_term f D) (subst_term f A) (subst_term f U) (subst_term f v).
Proof. unfold selection;cbn [subst_formula];rewrite bounded_digit_subst,room_subst,!jump_subst,ArithmeticFusedDataEnvironment.limit_subst;reflexivity. Qed.
Definition selected G h M b T R i w q n D A U v (HS:derives G (segment h M b T))
 (J:derives G (Le (room R i (Succ q)) h)) (DW:derives G (digitF T b i w)) (DV:derives G (digitF T b (jump R i) v))
 (BX:derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) (iterate 313 w))) :
 derives G (selection h T b R i q n D A U v).
Proof. pose proof (next_room G h R i q J) as K;apply and_intro;[exact DV|apply and_intro;[|exact K]].
 exact (grow G h M b T R i w v _ HS (index_limit _ _ _ _ _ K) DW DV BX). Defined.
Definition allocate G h M b T R i w q n D A U (HS:derives G (segment h M b T))
 (J:derives G (Le (room R i (Succ q)) h)) (DW:derives G (digitF T b i w))
 (BX:derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) (iterate 313 w))) :
 derives G (BEx M (selection (shift_term h) (shift_term T) (shift_term b) (shift_term R) (shift_term i) (shift_term q)
  (shift_term n) (shift_term D) (shift_term A) (shift_term U) (Var 0))).
Proof.
 pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
 pose proof (renaming _ _ S J) as PJ;cbn [rename_formula] in PJ;rewrite room_rename in PJ;cbn [rename_term] in PJ.
 pose proof (renaming _ _ S DW) as PW;rewrite bounded_digit_rename in PW.
 pose proof (renaming _ _ S BX) as PX;cbn [rename_formula] in PX;rewrite ArithmeticFusedDataEnvironment.limit_rename,iterate_rename in PX.
 eapply ex_elim;[exact (node_digits G T b M (jump R i) (segment_node G h M b T _ HS (index_limit _ _ _ _ _ (next_room G h R i q J))))|].
 apply (ex_intro _ _ (Var 0));unfold inst,shift_formula;cbn [subst_formula rename_formula subst_term rename_term replace_zero];
 rewrite selection_rename,selection_subst;cbn [subst_term rename_term replace_zero];rewrite !rename_shift,!instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|].
 eapply selected;[apply under;exact PS|apply under;exact PJ|apply under;exact PW| |apply under;exact PX].
 unfold shift_term;rewrite <-jump_rename;eapply and_right;apply here. Defined.

Definition typed_data G P n D A U w (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D U A))
 (BH:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound P) w)) :
 derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) (iterate 313 w)).
Proof.
 assert (F:forall j,derives G (Le (nth j [n;D;U;A] Zero) w)).
 { intro j;eapply transitive;[|exact BH];apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;U;A] j TU). }
 exact (data G n D A U w (F 0) (F 1) (F 3) (F 2)). Defined.
End ArithmeticWorkerBodyReserve.
Print Assumptions ArithmeticWorkerBodyReserve.remaining.
Print Assumptions ArithmeticWorkerBodyReserve.allocate.
Print Assumptions ArithmeticWorkerBodyReserve.typed_data.
