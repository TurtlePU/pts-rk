(** A lambda application with normal operands has at most its original beta
    contractum as a successor. Its profile can be reconstructed from that
    contractum by removing the initial step from an observed digit history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
  ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution
  ArithmeticBoundedDigits ArithmeticTableAppend ArithmeticDigitTotality ArithmeticDivisionTotality ArithmeticExponentLaws
  ArithmeticAdditionOrder ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticBetaPrefix ArithmeticOriginalStepProgram
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions
  ArithmeticHornProofs ArithmeticSubstitutionFunctionality ArithmeticNormalStepExclusion
  ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryConstructors
  ArithmeticPartialWorkerProfile ArithmeticTerminalWorkerProfile.
Module ArithmeticLambdaWorkerProfile.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticNormalStepExclusion.ArithmeticNormalStepExclusion
  ArithmeticOriginalStepProgram.ArithmeticOriginalStepProgram ArithmeticTerminalWorkerProfile.ArithmeticTerminalWorkerProfile.

Definition principal G M Q W R n A b u v y
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v])) :
  branch beta_rule G M R (Succ W) Q (Succ M) (query n (ArithmeticBetaPrefix.redex A b u) y) (Eq y v).
Proof.
  pose proof (push 5 M G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 5 M G _ HS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;
    cbn [map rename_term] in PS.
  unfold branch;rewrite beta_size;unfold raise;cbn [rename_formula].
  pose (args:=[Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4]).
  match goal with |-derives ?C _=>
    pose proof (argument C beta_rule R (Succ W) Q (Succ M) Context args [n;ArithmeticBetaPrefix.redex A b u;y] 1 eq_refl (here _ _)) as ES;
    pose proof (argument C beta_rule R (Succ W) Q (Succ M) Context args [n;ArithmeticBetaPrefix.redex A b u;y] 2 eq_refl (here _ _)) as EY;
    pose proof (external_premise C beta_rule R (Succ W) Q (Succ M) (query n (ArithmeticBetaPrefix.redex A b u) y) 0
      Substitute [Zero;Var 3;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HW
  end.
  rewrite beta_size in ES,EY,HW;cbn [args nth] in ES,EY;unfold up in ES;rewrite ArithmeticBetaPrefix.redex_rename in ES.
  eapply ArithmeticSubstitutionFunctionality.substitution_unique;[apply under;exact PR| |apply under;exact PS].
  eapply ArithmeticFactTransport.transport;[|exact HW]. split;[apply eq_reflexivity|].
  split;[eapply binary_second;exact ES|]. split;[eapply binary_second;eapply binary_first;exact ES|].
  split;[exact EY|exact tt].
Defined.

Definition context_case G q side M Q W R n A b u v y
  (TF:derives G (terminal M Q n (binary TLam A b))) (TU:derives G (terminal M Q n u)) :
  branch (original_rule q side) G M R (Succ W) Q (Succ M) (query n (ArithmeticBetaPrefix.redex A b u) y) (Eq y v).
Proof.
  pose proof (push 4 M G _ TF) as PF;unfold raise in PF;rewrite terminal_rename,binary_rename in PF.
  pose proof (push 4 M G _ TU) as PU;unfold raise in PU;rewrite terminal_rename in PU.
  unfold branch;rewrite rule_size;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C (original_rule q side) R (Succ W) Q (Succ M) Context (node_arguments q side)
       [n;ArithmeticBetaPrefix.redex A b u;y] 0 (rule_head q side) (here _ _)) as EN;
    pose proof (argument C (original_rule q side) R (Succ W) Q (Succ M) Context (node_arguments q side)
       [n;ArithmeticBetaPrefix.redex A b u;y] 1 (rule_head q side) (here _ _)) as ES;
    pose proof (recursive_premise C (original_rule q side) R (Succ W) Q (Succ M) (query n (ArithmeticBetaPrefix.redex A b u) y) 0 Context
       [child_context q side;child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS
  end.
  rewrite rule_size in ES,EN,HS;cbn [node_arguments nth] in ES,EN;unfold up in ES;rewrite ArithmeticBetaPrefix.redex_rename in ES.
  destruct q.
  - eapply (ArithmeticTreeDeductions.unary_distinct _ TPi TApp);[discriminate|exact ES].
  - eapply (ArithmeticTreeDeductions.unary_distinct _ TLam TApp);[discriminate|exact ES].
  - destruct side.
    + eapply exclude;[apply under;exact PF|]. eapply ArithmeticFactTransport.transport;[|exact HS].
      split;[exact EN|split;[eapply binary_first;exact ES|split;[apply eq_reflexivity|exact tt]]].
    + eapply exclude;[apply under;exact PU|]. eapply ArithmeticFactTransport.transport;[|exact HS].
      split;[exact EN|split;[eapply binary_second;exact ES|split;[apply eq_reflexivity|exact tt]]].
Defined.

Theorem invert G M Q W R n A b u v y
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (MQ:derives G (model M R (Succ W) Q))
  (TF:derives G (terminal M Q n (binary TLam A b))) (TU:derives G (terminal M Q n u))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v]))
  (HY:derives G (fact M Q n (ArithmeticBetaPrefix.redex A b u) y)) : derives G (Eq y v).
Proof.
  eapply cases;[|exact MQ|exact HY].
  split;[exact (principal G M Q W R n A b u v y MR HS)|].
  split;[exact (context_case G PiNode true M Q W R n A b u v y TF TU)|].
  split;[exact (context_case G PiNode false M Q W R n A b u v y TF TU)|].
  split;[exact (context_case G LamNode true M Q W R n A b u v y TF TU)|].
  split;[exact (context_case G LamNode false M Q W R n A b u v y TF TU)|].
  split;[exact (context_case G AppNode true M Q W R n A b u v y TF TU)|].
  split;[exact (context_case G AppNode false M Q W R n A b u v y TF TU)|exact tt].
Qed.

Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
  ArithmeticPartialWorkerProfile.ArithmeticPartialWorkerProfile.

Definition digit_table G L K b i x (HE:derives G (Eq L K)) (HD:derives G (digitF L b i x)) :
  derives G (digitF K b i x).
Proof.
  pose proof (eq_subst G L K (digitF (Var 0) (shift_term b) (shift_term i) (shift_term x))) as Z.
  unfold inst in Z;rewrite !bounded_digit_subst,!instantiate_shift_term in Z;exact (Z HE HD).
Defined.
Definition digit_value G L b i x y (HE:derives G (Eq x y)) (HD:derives G (digitF L b i x)) :
  derives G (digitF L b i y).
Proof.
  pose proof (eq_subst G x y (digitF (shift_term L) (shift_term b) (shift_term i) (Var 0))) as Z.
  unfold inst in Z;rewrite !bounded_digit_subst,!instantiate_shift_term in Z;exact (Z HE HD).
Defined.

Definition low_digit G M L P a x i y (HE:derives G (Eq L (append M P a x)))
  (HI:derives G (Le i a)) (HD:derives G (digitF L (width M) i y)) : derives G (digitF P (width M) i y).
Proof.
  pose proof (digit_table G L _ _ i y HE HD) as DA.
  pose proof (renaming _ _ S DA) as PA;rewrite bounded_digit_rename,append_rename,width_rename in PA.
  pose proof (renaming _ _ S HI) as PI;cbn [rename_formula] in PI.
  eapply ex_elim;[apply (ArithmeticDigitTotality.total G P (width M) i)|].
  unfold shift_formula;rewrite bounded_digit_rename,width_rename.
  eapply digit_value;[|eapply and_right;apply here].
  eapply ArithmeticNormalHistoryTraversal.digit_unique;[|apply under;exact PA].
  apply ArithmeticTableAppend.old_digit;[apply successor_monotone,under;exact PI|eapply and_right;apply here].
Defined.

Definition low_pair G M Q n L P a x k u v (HE:derives G (Eq L (append M P a x)))
  (HI:derives G (Le (Succ k) a)) (HP:derives G (pair M Q n L k u v)) : derives G (row M Q n P k).
Proof.
  eapply ArithmeticNormalHistoryRows.introduce_row.
  - eapply low_digit;[exact HE|exact HI|eapply and_left;exact HP].
  - eapply low_digit;[exact HE|apply ArithmeticCallBounds.forget_successor;exact HI|eapply and_left;eapply and_right;exact HP].
  - eapply and_right;eapply and_right;exact HP.
Defined.
Definition low_row G M Q n L P a x k (HE:derives G (Eq L (append M P a x)))
  (HI:derives G (Le (Succ k) a)) (HR:derives G (row M Q n L k)) : derives G (row M Q n P k).
Proof.
  pose proof (push 2 M G _ HE) as PE;unfold raise in PE;cbn [rename_formula] in PE;rewrite append_rename in PE.
  pose proof (push 2 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
  unfold row in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite row_rename.
  eapply low_pair;[apply under;exact PE|apply under;exact PI|apply here].
Defined.
Definition low_rows G M Q n L P a x (HE:derives G (Eq L (append M P a x)))
  (HR:derives G (rows M Q n L a)) : derives G (rows M Q n P a).
Proof.
  pose proof (renaming _ _ S HE) as PE;cbn [rename_formula] in PE;rewrite append_rename in PE.
  pose proof (renaming _ _ S HR) as PR;rewrite rows_rename in PR.
  unfold rows,before;apply all_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>change (derives C (row (shift_term M) (shift_term Q) (shift_term n) (shift_term P) (Var 0))) end.
  eapply low_row;[do 2 apply under;exact PE|apply here|eapply ArithmeticNormalHistoryRows.use_rows;[do 2 apply under;exact PR|apply here]].
Defined.

Definition low_history G M Q n L P a x v e (HE:derives G (Eq L (append M P a x)))
  (BP:derives G (Le (Succ P) (limit M a))) (BA:derives G (Le a M))
  (DE:derives G (digitF L (width M) Zero e)) (DV:derives G (digitF L (width M) a v))
  (HR:derives G (rows M Q n L a)) : derives G (history M Q n v e a P).
Proof.
  apply and_intro;[exact BA|]. apply and_intro;[exact BP|].
  apply and_intro;[eapply low_digit;[exact HE|apply zero|exact DE]|].
  apply and_intro;[eapply low_digit;[exact HE|apply reflexive|exact DV]|].
  eapply low_rows;[exact HE|exact HR].
Defined.

Definition prefix M Q n v e a := BEx (storage M)
  (history (shift_term M) (shift_term Q) (shift_term n) (shift_term v) (shift_term e) (shift_term a) (Var 0)).
Lemma prefix_rename M Q n v e a f : rename_formula f (prefix M Q n v e a)=
  prefix (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f v) (rename_term f e) (rename_term f a).
Proof. unfold prefix,BEx;cbn [rename_formula];rewrite history_rename,?storage_rename,!rename_shift;reflexivity. Qed.
Definition prefix_value G M Q n v e a P (HH:derives G (history M Q n v e a P)) : derives G (prefix M Q n v e a).
Proof.
  apply (ex_intro _ _ P);unfold inst;cbn [subst_formula];rewrite history_subst,!instantiate_shift_term.
  apply and_intro;[eapply ArithmeticNormalHistoryConstructors.table_storage;exact HH|exact HH].
Defined.

Definition trim G M Q n L a v e (BA:derives G (Le a M))
  (DE:derives G (digitF L (width M) Zero e)) (DV:derives G (digitF L (width M) a v))
  (HR:derives G (rows M Q n L a)) : derives G (prefix M Q n v e a).
Proof.
  assert (D:derives G (ArithmeticDivisionTotality.division L (limit M a))).
  { apply ArithmeticDivisionTotality.total. eapply transitive;[apply successor_monotone,zero|apply ArithmeticExponentLaws.lower]. }
  unfold ArithmeticDivisionTotality.division in D.
  change (derives G (exists_block 2 L (ArithmeticDivisionTotality.certificate
    (shift_term (shift_term L)) (shift_term (shift_term (limit M a))) (Var 1) (Var 0)))) in D.
  pose proof (push 2 L G _ BA) as PA;unfold raise in PA;cbn [rename_formula] in PA.
  pose proof (push 2 L G _ DE) as PE;unfold raise in PE;rewrite bounded_digit_rename,width_rename in PE.
  pose proof (push 2 L G _ DV) as PV;unfold raise in PV;rewrite bounded_digit_rename,width_rename in PV.
  pose proof (push 2 L G _ HR) as PR;unfold raise in PR;rewrite rows_rename in PR.
  eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D].
  unfold raise;rewrite prefix_rename.
  unfold shift_term in *;rewrite !ArithmeticEquality.rename_term_comp,!limit_rename.
  eapply prefix_value. eapply (low_history _ _ _ _ (up 2 L) (Var 0) _ (Var 1));
    [|eapply and_right;apply here|apply under;exact PA|apply under;exact PE|apply under;exact PV|apply under;exact PR].
  eapply ArithmeticEquality.transitivity;[eapply and_left;apply here|apply ArithmeticAdditionOrder.commutative].
Defined.

Definition only M Q n t v := BAll M
  (Imp (fact (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0))
       (Eq (Var 0) (shift_term v))).
Lemma only_rename M Q n t v f : rename_formula f (only M Q n t v)=
  only (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold only,BAll;cbn [rename_formula];rewrite fact_rename;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition use_only G M Q n t v y (HO:derives G (only M Q n t v))
  (HS:derives G (fact M Q n t y)) : derives G (Eq y v).
Proof.
  pose proof (all_elim _ _ y HO) as D;unfold inst in D;cbn [subst_formula subst_term replace_zero] in D;
    rewrite fact_subst,!instantiate_shift_term in D.
  eapply imp_elim;[eapply imp_elim;[exact D|]|exact HS].
  apply reflects;exact (ArithmeticCheckerFacts.field_bound G Q (Succ M) Context [n;t;y] 2 HS).
Defined.

Definition only_contractum G M Q W R n A b u v
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (MQ:derives G (model M R (Succ W) Q))
  (TF:derives G (terminal M Q n (binary TLam A b))) (TU:derives G (terminal M Q n u))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v])) :
  derives G (only M Q n (ArithmeticBetaPrefix.redex A b u) v).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MQ) as PQ;rewrite model_rename in PQ.
  pose proof (renaming _ _ S TF) as PF;rewrite terminal_rename,binary_rename in PF.
  pose proof (renaming _ _ S TU) as PU;rewrite terminal_rename in PU.
  pose proof (renaming _ _ S HS) as PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
  apply all_intro,imp_intro,imp_intro. unfold shift_term;rewrite ArithmeticBetaPrefix.redex_rename.
  eapply invert; [do 2 apply under;exact PR|do 2 apply under;exact PQ|do 2 apply under;exact PF|
    do 2 apply under;exact PU|do 2 apply under;exact PS|apply here].
Defined.

Definition successor_digit G M Q n t v L l a (HO:derives G (only M Q n t v))
  (HE:derives G (Eq l (Succ a))) (DT:derives G (digitF L (width M) l t))
  (HR:derives G (rows M Q n L l)) : derives G (digitF L (width M) a v).
Proof.
  pose proof (ArithmeticNormalHistoryTraversal.previous G M Q n L l a t HE DT HR) as D.
  pose proof (renaming _ _ S HO) as PO;rewrite only_rename in PO.
  eapply ex_elim;[exact D|]. unfold shift_formula;rewrite bounded_digit_rename,width_rename.
  eapply digit_value;[eapply use_only;[apply under;exact PO|eapply and_right;eapply and_right;apply here]|
    eapply and_left;eapply and_right;apply here].
Defined.

Definition observe_prefix G M Q n v H V e a (HP:derives G (profile M Q n v H V))
  (BE:derives G (Le e (storage M))) (BA:derives G (Le a (Succ H)))
  (HR:derives G (prefix M Q n v e a)) : derives G (And (Le a H) (Le e V)).
Proof.
  pose proof (renaming _ _ S HP) as PP;rewrite profile_rename in PP.
  pose proof (renaming _ _ S BE) as PE;cbn [rename_formula] in PE;rewrite storage_rename in PE.
  pose proof (renaming _ _ S BA) as PA;cbn [rename_formula rename_term] in PA.
  eapply ex_elim;[exact HR|]. eapply observe;[apply under;exact PP|apply under;exact PE|
    apply under;exact PA|eapply and_right;apply here].
Defined.

Definition successor_bound G M Q n t v H V e l L a
  (HO:derives G (only M Q n t v)) (HP:derives G (profile M Q n v H V))
  (BE:derives G (Le e (storage M))) (BL:derives G (Le l (Succ (Succ H))))
  (HE:derives G (Eq l (Succ a))) (HH:derives G (history M Q n t e l L)) :
  derives G (And (Le l (Succ H)) (Le e V)).
Proof.
  pose proof (length_bound G M Q n t e l L HH) as BM.
  pose proof (trace_rows G M Q n t e l L HH) as R.
  assert (BAL:derives G (Le a l)).
  { eapply right_equality;[apply symmetry;exact HE|apply successor_right,reflexive]. }
  assert (BAH:derives G (Le a (Succ H))).
  { apply reflects;eapply left_equality;[exact HE|exact BL]. }
  pose proof (trim G M Q n L a v e (transitive _ _ _ _ BAL BM) (initial G M Q n t e l L HH)
    (successor_digit G M Q n t v L l a HO HE (last G M Q n t e l L HH) R)
    (ArithmeticNormalHistoryTraversal.shorten G M Q n L l a BAL R)) as D.
  pose proof (observe_prefix G M Q n v H V e a HP BE BAH D) as bounds.
  apply and_intro;[eapply left_equality;[apply symmetry;exact HE|apply successor_monotone;eapply and_left;exact bounds]|
    eapply and_right;exact bounds].
Defined.

Definition inverse_observation G M Q n t v H V e l L
  (HO:derives G (only M Q n t v)) (HP:derives G (profile M Q n v H V))
  (BT:derives G (Le t V)) (BE:derives G (Le e (storage M)))
  (BL:derives G (Le l (Succ (Succ H)))) (HH:derives G (history M Q n t e l L)) :
  derives G (And (Le l (Succ H)) (Le e V)).
Proof.
  eapply or_elim;[apply (ArithmeticNormalHistoryTraversal.split G l)| |].
  - apply and_intro.
    + eapply left_equality;[apply symmetry,here|apply zero].
    + eapply left_equality;[|apply under;exact BT].
      eapply (ArithmeticNormalHistoryTraversal.finish _ M L l t e);[apply here|
        apply under;exact (last G M Q n t e l L HH)|apply under;exact (initial G M Q n t e l L HH)].
  - pose proof (renaming _ _ S HO) as PO;rewrite only_rename in PO.
    pose proof (renaming _ _ S HP) as PP;rewrite profile_rename in PP.
    pose proof (renaming _ _ S BE) as PE;cbn [rename_formula] in PE;rewrite storage_rename in PE.
    pose proof (renaming _ _ S BL) as PL;cbn [rename_formula rename_term] in PL.
    pose proof (renaming _ _ S HH) as PH;rewrite history_rename in PH.
    eapply ex_elim;[apply here|].
    eapply successor_bound;[do 2 apply under;exact PO|do 2 apply under;exact PP|do 2 apply under;exact PE|
      do 2 apply under;exact PL|eapply and_right;apply here|do 2 apply under;exact PH].
Defined.

Theorem inverse_profile G M Q n t v H V (HO:derives G (only M Q n t v))
  (HP:derives G (profile M Q n v H V)) (BH:derives G (Le (Succ (Succ H)) M))
  (BM:derives G (Le t M)) (BT:derives G (Le t V)) : derives G (profile M Q n t (Succ H) V).
Proof.
  apply and_intro;[exact BH|]. apply and_intro;[exact BM|].
  pose proof (push 3 (storage M) G _ HO) as PO;unfold raise in PO;rewrite only_rename in PO.
  pose proof (push 3 (storage M) G _ HP) as PP;unfold raise in PP;rewrite profile_rename in PP.
  pose proof (push 3 (storage M) G _ BT) as PT;unfold raise in PT;cbn [rename_formula] in PT.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
  eapply inverse_observation;[do 2 apply under;exact PO|do 2 apply under;exact PP|do 2 apply under;exact PT|
    |apply under,here|apply here].
  do 4 apply under. rewrite <- storage_rename.
  replace (rename_term (fun i=>3+i) (storage M)) with
    (shift_term (shift_term (shift_term (storage M)))) by
    (unfold shift_term; rewrite !ArithmeticEquality.rename_term_comp;reflexivity).
  apply here.
Qed.

Theorem beta_expansion G N T M Q W R n A b u v H V
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (MQ:derives G (model M R (Succ W) Q))
  (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
  (NF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;binary TLam A b]))
  (NU:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;u]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v]))
  (HP:derives G (profile M Q n v H V)) (BH:derives G (Le (Succ (Succ H)) M))
  (BM:derives G (Le (ArithmeticBetaPrefix.redex A b u) M))
  (BT:derives G (Le (ArithmeticBetaPrefix.redex A b u) V)) :
  derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) (Succ H) V).
Proof.
  eapply inverse_profile;[|exact HP|exact BH|exact BM|exact BT].
  eapply only_contractum;[exact MR|exact MQ|eapply normal_terminal;[exact MN|exact MQ|exact NF]|
    eapply normal_terminal;[exact MN|exact MQ|exact NU]|exact HS].
Qed.

Definition reconstruction M Q n t v H V :=
  And (Le (Succ (Succ H)) M) (And (Le t M) (And (Le t V) (profile M Q n v H V))).

Theorem beta_equivalence G N T M Q W R n A b u v H V
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (MQ:derives G (model M R (Succ W) Q))
  (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
  (NF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;binary TLam A b]))
  (NU:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;u]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v]))
  (BC:derives G (Le (step_capacity n V W) M)) :
  derives G (Iff (profile M Q n (ArithmeticBetaPrefix.redex A b u) (Succ H) V)
                 (reconstruction M Q n (ArithmeticBetaPrefix.redex A b u) v H V)).
Proof.
  apply and_intro;apply imp_intro.
  - apply and_intro;[eapply and_left;apply here|].
    apply and_intro;[eapply and_left;eapply and_right;apply here|].
    apply and_intro;[apply (current _ M Q n _ (Succ H) V),here|].
    eapply after_step;[apply here|eapply beta_edge;[apply here|apply under;exact MQ|apply under;exact HS|apply under;exact BC]].
  - eapply beta_expansion;[apply under;exact MR|apply under;exact MQ|apply under;exact MN|
      apply under;exact NF|apply under;exact NU|apply under;exact HS| | | |].
    + do 3 eapply and_right;apply here.
    + eapply and_left;apply here.
    + eapply and_left;eapply and_right;apply here.
    + eapply and_left;do 2 eapply and_right;apply here.
Qed.

Definition sentence := ArithmeticQuantifierBlocks.alls 13
  (let N:=Var 12 in let T:=Var 11 in let M:=Var 10 in let Q:=Var 9 in let W:=Var 8 in let R:=Var 7 in
   let n:=Var 6 in let A:=Var 5 in let b:=Var 4 in let u:=Var 3 in let v:=Var 2 in let H:=Var 1 in let V:=Var 0 in
   let t:=ArithmeticBetaPrefix.redex A b u in
   Imp (ArithmeticCheckerFacts.model W R (Succ W)) (Imp (model M R (Succ W) Q)
   (Imp (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N))
   (Imp (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;binary TLam A b])
   (Imp (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;u])
   (Imp (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v])
   (Imp (Le (step_capacity n V W) M)
        (Iff (profile M Q n t (Succ H) V) (reconstruction M Q n t v H V))))))))).
Theorem universal : derives [] sentence.
Proof.
  do 13 apply all_intro;do 7 apply imp_intro;eapply beta_equivalence;
   [do 6 apply under|do 5 apply under|do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here.
Qed.

End ArithmeticLambdaWorkerProfile.
Print Assumptions ArithmeticLambdaWorkerProfile.invert.
Print Assumptions ArithmeticLambdaWorkerProfile.trim.
Print Assumptions ArithmeticLambdaWorkerProfile.inverse_profile.
Print Assumptions ArithmeticLambdaWorkerProfile.beta_expansion.
Print Assumptions ArithmeticLambdaWorkerProfile.universal.
