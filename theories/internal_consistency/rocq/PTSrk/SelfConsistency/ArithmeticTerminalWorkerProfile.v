(** Every coded normal form has a zero-height original-step profile. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  StructuralCodes ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
  ArithmeticClauseRenaming ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalViews
  ArithmeticNormalInversion ArithmeticNormalAtomicView ArithmeticFactTransport
  ArithmeticOriginalStepProgram ArithmeticNormalStepExclusionSyntax ArithmeticNormalStepExclusion
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticRelativeHornActions ArithmeticHornProofs ArithmeticBinaryConstructors ArithmeticBetaPrefix
  ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticPartialWorkerProfile.
Module ArithmeticTerminalWorkerProfile.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticNormalStepExclusionSyntax.ArithmeticNormalStepExclusionSyntax
  ArithmeticNormalStepExclusion.ArithmeticNormalStepExclusion ArithmeticOriginalStepProgram.ArithmeticOriginalStepProgram.

Definition beta_source G N R m T n A b z
  (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
  (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal
    [n;ArithmeticBetaPrefix.redex A b z])) : derives G Bot.
Proof.
  pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp N R m T (Succ N) n _
    ltac:(discriminate) HM HN) as atomic.
  pose proof (ArithmeticNormalViews.node_children G AppNode N R m T (Succ N) n
    (binary TLam A b) z HM atomic) as children.
  exact (ArithmeticNormalInversion.atomic_no_lambda G N R m T (Succ N) n A b HM
    (and_left _ _ _ children)).
Defined.

Definition beta_case G N R m T V U s n u
  (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s])) :
  branch beta_rule G V R m U (Succ V) (query n s u) Bot.
Proof.
  pose proof (push 5 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
  pose proof (push 5 V G _ HF) as PF;unfold raise in PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;
    cbn [map rename_term] in PF.
  unfold branch;rewrite beta_size.
  pose (args:=[Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4]).
  match goal with |-derives ?C _=>
    pose proof (argument C beta_rule R m U (Succ V) Context args [n;s;u] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C beta_rule R m U (Succ V) Context args [n;s;u] 1 eq_refl (here _ _)) as HT
  end.
  eapply (beta_source _ (up 5 N) (up 5 R) (up 5 m) (up 5 T) (Var 0) (Var 1) (Var 2) (Var 3));
    [apply under;exact PM|].
  eapply ArithmeticFactTransport.transport;[|apply under;exact PF].
  split; [apply symmetry;exact HN|split;[apply symmetry;exact HT|exact tt]].
Defined.

Definition original_rule q (side:bool) := if side then left_rule q else right_rule q.
Lemma rule_size q side : local_count (body (original_rule q side))=4.
Proof. destruct side;[apply left_size|apply right_size]. Qed.
Lemma rule_head q side : head (body (original_rule q side))=invoke Context (node_arguments q side).
Proof. destruct side,q;reflexivity. Qed.
Definition node_case G q side N R m T V U s n u
 (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (HP:derives G (before (property N V T U) s))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s])) :
 branch (original_rule q side) G V R m U (Succ V) (query n s u) Bot.
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HF) as PF;unfold raise in PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 unfold branch;rewrite rule_size.
 match goal with |-derives ?C _=>
 pose proof (argument C (original_rule q side) R m U (Succ V) Context (node_arguments q side) [n;s;u] 0 (rule_head q side) (here _ _)) as HN;
 pose proof (argument C (original_rule q side) R m U (Succ V) Context (node_arguments q side) [n;s;u] 1 (rule_head q side) (here _ _)) as HT;
 pose proof (recursive_premise C (original_rule q side) R m U (Succ V) (query n s u) 0 Context
 [child_context q side;child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS
 end.
 rewrite rule_size in HN,HT,HS;cbn [node_arguments nth] in HN,HT.
 match goal with |-derives ?C _=>assert (PN:derives C (ArithmeticNormalizedFacts.fact (up 4 T) (Succ (up 4 N)) ArithmeticNormalizedProgram.Normal
 [Var 0;binary (tag q) (Var 1) (Var 2)])) by
 (eapply ArithmeticFactTransport.transport;[|apply under;exact PF];split;[apply symmetry;exact HN|split;[apply symmetry;exact HT|exact tt]]);
 pose proof (normal_children C q (up 4 N) (up 4 R) (up 4 m) (up 4 T) (Var 0) (Var 1) (Var 2) (under _ _ _ PM) PN) as PC
 end.
 eapply (use_at _ (up 4 N) (up 4 V) (up 4 T) (up 4 U) (child side) (child_context q side) (Var 3)).
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HT|destruct side;[apply first_bound|apply second_bound]]].
 - destruct side;[eapply and_left|eapply and_right];exact PC.
 - exact HS.
Defined.
Definition original_point G N R m T V U s n u
 (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V R m U)) (HP:derives G (before (property N V T U) s))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s]))
 (HS:derives G (fact V U n s u)) : derives G Bot.
Proof.
 eapply cases;[|exact MS|exact HS].
 split;[exact (beta_case G N R m T V U s n u HM HF)|].
 split;[exact (node_case G PiNode true N R m T V U s n u HM HP HF)|].
 split;[exact (node_case G PiNode false N R m T V U s n u HM HP HF)|].
 split;[exact (node_case G LamNode true N R m T V U s n u HM HP HF)|].
 split;[exact (node_case G LamNode false N R m T V U s n u HM HP HF)|].
 split;[exact (node_case G AppNode true N R m T V U s n u HM HP HF)|].
 split;[exact (node_case G AppNode false N R m T V U s n u HM HP HF)|exact tt].
Defined.
Definition original_at G N R m T V U s (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V R m U)) (HP:derives G (before (property N V T U) s)) : derives G (at_code N V T U s).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 2 V G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply original_point;[relax PM|relax PS|relax PP|apply under,here|apply here].
Defined.
Definition all_original G N R m T V U (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V R m U)) : derives G (All (property N V T U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 apply all_intro,imp_intro;eapply original_at;[apply under;exact PM|apply under;exact PS|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property N V T U)) end;apply here.
Defined.
Definition no_original_step G N R m T V U n s u (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V R m U))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s]))
 (HS:derives G (fact V U n s u)) : derives G Bot.
Proof.
 pose proof (all_elim G _ s (all_original G N R m T V U HM MS)) as H;rewrite property_inst in H.
 exact (use_at G N V T U s n u H HN HS).
Defined.

Definition terminal M Q n t := BAll M
  (Not (fact (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0))).
Lemma terminal_rename M Q n t f : rename_formula f (terminal M Q n t)=
  terminal (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f t).
Proof. unfold terminal,BAll,Not;cbn [rename_formula];rewrite fact_rename,!rename_shift;reflexivity. Qed.

Definition exclude G M Q n t v (HT:derives G (terminal M Q n t))
  (HS:derives G (fact M Q n t v)) : derives G Bot.
Proof.
  pose proof (all_elim _ _ v HT) as P;unfold inst,Not in P;cbn [subst_formula subst_term replace_zero] in P;
    rewrite fact_subst,!instantiate_shift_term in P.
  eapply imp_elim; [eapply imp_elim;[exact P|]|exact HS].
  apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G Q (Succ M) Context [n;t;v] 2 HS).
Defined.

Definition normal_terminal G N R m T M Q n t
  (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
  (MQ:derives G (model M R m Q))
  (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;t])) :
  derives G (terminal M Q n t).
Proof.
  pose proof (renaming _ _ S HM) as PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
  pose proof (renaming _ _ S MQ) as PQ;rewrite model_rename in PQ.
  pose proof (renaming _ _ S HN) as PN;rewrite ArithmeticNormalizedFacts.fact_rename in PN;
    cbn [map rename_term] in PN.
  apply all_intro,imp_intro,imp_intro.
  eapply no_original_step;[do 2 apply under;exact PM|do 2 apply under;exact PQ|do 2 apply under;exact PN|apply here].
Defined.

Definition positive_history G M Q n t e l L
  (HT:derives G (terminal M Q n t))
  (HH:derives G (ArithmeticNormalHistorySyntax.history M Q n t e l L))
  (HL:derives G (Eq l (Succ Zero))) : derives G Bot.
Proof.
  pose proof (ArithmeticNormalHistoryTraversal.previous G M Q n L l Zero t HL
    (ArithmeticNormalHistorySyntax.last G M Q n t e l L HH)
    (ArithmeticNormalHistorySyntax.trace_rows G M Q n t e l L HH)) as E.
  pose proof (renaming _ _ S HT) as PT;rewrite terminal_rename in PT.
  eapply ex_elim;[exact E|]. eapply exclude;[apply under;exact PT|].
  eapply and_right;eapply and_right;apply here.
Defined.

Definition terminal_observation G M Q n t e l L
  (HT:derives G (terminal M Q n t)) (HL:derives G (Le l (Succ Zero)))
  (HH:derives G (ArithmeticNormalHistorySyntax.history M Q n t e l L)) :
  derives G (And (Le l Zero) (Le e t)).
Proof.
  eapply or_elim;[exact (forward _ _ _ (arithmetic _ _ (order_successor l Zero)) HL)| |].
  - apply and_intro;[apply here|]. eapply left_equality;[|apply reflexive].
    eapply (ArithmeticNormalHistoryTraversal.finish _ M L l t e);
      [eapply forward;[apply arithmetic,order_zero|apply here]|
       apply under;exact (ArithmeticNormalHistorySyntax.last G M Q n t e l L HH)|
       apply under;exact (ArithmeticNormalHistorySyntax.initial G M Q n t e l L HH)].
  - apply false_elim. eapply positive_history;[apply under;exact HT|apply under;exact HH|apply here].
Defined.

Theorem terminal_profile G M Q n t
  (HT:derives G (terminal M Q n t))
  (BM:derives G (Le (Succ Zero) M)) (BT:derives G (Le t M)) :
  derives G (ArithmeticPartialWorkerProfile.profile M Q n t Zero t).
Proof.
  apply and_intro;[exact BM|]. apply and_intro;[exact BT|].
  pose proof (push 3 (ArithmeticNormalHistorySyntax.storage M) G _ HT) as PT.
  unfold raise in PT;rewrite terminal_rename in PT.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
  eapply terminal_observation;[do 2 apply under;exact PT|apply under,here|apply here].
Qed.

Theorem normal_profile G N R m T M Q n t
  (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
  (MQ:derives G (model M R m Q))
  (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;t]))
  (BM:derives G (Le (Succ Zero) M)) (BT:derives G (Le t M)) :
  derives G (ArithmeticPartialWorkerProfile.profile M Q n t Zero t).
Proof. apply terminal_profile;[eapply normal_terminal;eassumption|exact BM|exact BT]. Qed.

Definition sentence := ArithmeticQuantifierBlocks.alls 8
  (let N:=Var 7 in let R:=Var 6 in let m:=Var 5 in let T:=Var 4 in let M:=Var 3 in
   let Q:=Var 2 in let n:=Var 1 in let t:=Var 0 in
   Imp (ArithmeticNormalizedFacts.model N R m T (Succ N)) (Imp (model M R m Q)
     (Imp (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;t])
       (Imp (Le (Succ Zero) M) (Imp (Le t M) (ArithmeticPartialWorkerProfile.profile M Q n t Zero t)))))).
Theorem universal : derives [] sentence.
Proof.
  do 8 apply all_intro;do 5 apply imp_intro;eapply normal_profile;
    [do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here.
Qed.

End ArithmeticTerminalWorkerProfile.
Print Assumptions ArithmeticTerminalWorkerProfile.no_original_step.
Print Assumptions ArithmeticTerminalWorkerProfile.terminal_profile.
Print Assumptions ArithmeticTerminalWorkerProfile.normal_profile.
Print Assumptions ArithmeticTerminalWorkerProfile.universal.
