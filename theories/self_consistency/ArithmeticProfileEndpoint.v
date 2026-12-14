(** Bounded descent on a coded profile constructs a history to a terminal
    endpoint. Scope can be retained at a fixed carrier during the descent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCheckerInversion ArithmeticHornModelSubstitution ArithmeticOriginalStepProgram
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticPartialWorkerProfile
 ArithmeticTerminalWorkerProfile ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticOriginalStepScopeSyntax ArithmeticOriginalStepScope ArithmeticScopeModelRecovery ArithmeticScopeCarrier
 ArithmeticModelCarrier ArithmeticNormalChoice ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels
 ArithmeticNormalChoiceSyntax ArithmeticNormalOriginal ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticNormalStepProgram ArithmeticStepBridgeBounds ArithmeticNumericEnvelopes.
Module ArithmeticProfileEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOriginalStepProgram.ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticPartialWorkerProfile.ArithmeticPartialWorkerProfile ArithmeticTerminalWorkerProfile.ArithmeticTerminalWorkerProfile.

Inductive mode := Plain | Scoped.
(** f lists the original-step carrier, step table, scope depth, endpoint-code
    budget, scope checker carrier and scope checker table. *)
Definition keep k (f:nat->term) t := match k with
 | Plain=>Eq Zero Zero
 | Scoped=>ArithmeticCheckerFacts.fact (f 5) (Succ (f 4)) Scope [f 2;t]
 end.
Definition edge k f t u := Imp (keep k f t) (Imp (fact (f 0) (f 1) (f 2) t u)
 (Imp (Le u (f 3)) (keep k f u))).
Definition preserves k f:=ArithmeticBoundedQuantifierBlocks.alls 2 (f 0)
 (edge k (fun j=>up 2 (f j)) (Var 1) (Var 0)).
Definition point k f t h e l L := And (Le l h) (And (Le e (f 3))
 (And (keep k f e) (And (terminal (f 0) (f 1) (f 2) e) (history (f 0) (f 1) (f 2) t e l L)))).
Definition result k f t h := ArithmeticBoundedQuantifierBlocks.exists_block 3 (storage (f 0))
 (point k (fun j=>up 3 (f j)) (up 3 t) (up 3 h) (Var 2) (Var 1) (Var 0)).
Definition leaf k f h t := Imp (keep k f t) (Imp (profile (f 0) (f 1) (f 2) t h (f 3)) (result k f t h)).
Definition at_height k f h := ArithmeticBoundedQuantifierBlocks.alls 1 (f 0)
 (leaf k (fun j=>up 1 (f j)) (up 1 h) (Var 0)).
Definition property k f:=at_height k (fun j=>shift_term (f j)) (Var 0).

Lemma keep_rename k f t rho : rename_formula rho (keep k f t)=keep k (fun j=>rename_term rho (f j)) (rename_term rho t).
Proof. destruct k;[reflexivity|apply ArithmeticCheckerFacts.fact_rename]. Qed.
Lemma keep_subst k f t rho : subst_formula rho (keep k f t)=keep k (fun j=>subst_term rho (f j)) (subst_term rho t).
Proof. destruct k;[reflexivity|apply ArithmeticCheckerFacts.fact_subst]. Qed.
Lemma edge_rename k f t u rho : rename_formula rho (edge k f t u)=edge k (fun j=>rename_term rho (f j)) (rename_term rho t) (rename_term rho u).
Proof. unfold edge;cbn [rename_formula];rewrite !keep_rename,fact_rename;reflexivity. Qed.
Lemma edge_subst k f t u sigma : subst_formula sigma (edge k f t u)=edge k (fun j=>subst_term sigma (f j)) (subst_term sigma t) (subst_term sigma u).
Proof. unfold edge;cbn [subst_formula];rewrite !keep_subst,fact_subst;reflexivity. Qed.
Lemma preserves_rename k f rho : rename_formula rho (preserves k f)=preserves k (fun j=>rename_term rho (f j)).
Proof. unfold preserves;rewrite all_block_rename,edge_rename;destruct k;unfold edge,keep;rewrite !up_rename;reflexivity. Qed.
Lemma terminal_subst M Q n t sigma : subst_formula sigma (terminal M Q n t)=
 terminal (subst_term sigma M) (subst_term sigma Q) (subst_term sigma n) (subst_term sigma t).
Proof. unfold terminal,BAll,Not;cbn [subst_formula];rewrite fact_subst,!lift_shift;reflexivity. Qed.
Lemma point_rename k f t h e l L rho : rename_formula rho (point k f t h e l L)=
 point k (fun j=>rename_term rho (f j)) (rename_term rho t) (rename_term rho h) (rename_term rho e) (rename_term rho l) (rename_term rho L).
Proof. unfold point;cbn [rename_formula];rewrite keep_rename,terminal_rename,history_rename;reflexivity. Qed.
Lemma point_subst k f t h e l L sigma : subst_formula sigma (point k f t h e l L)=
 point k (fun j=>subst_term sigma (f j)) (subst_term sigma t) (subst_term sigma h) (subst_term sigma e) (subst_term sigma l) (subst_term sigma L).
Proof. unfold point;cbn [subst_formula];rewrite keep_subst,terminal_subst,history_subst;reflexivity. Qed.
Lemma result_rename k f t h rho : rename_formula rho (result k f t h)=result k (fun j=>rename_term rho (f j)) (rename_term rho t) (rename_term rho h).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;destruct k;unfold point,keep;rewrite !up_rename;reflexivity. Qed.
Lemma result_subst k f t h sigma : subst_formula sigma (result k f t h)=result k (fun j=>subst_term sigma (f j)) (subst_term sigma t) (subst_term sigma h).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;destruct k;unfold point,keep;rewrite !lifted_up;reflexivity. Qed.
Lemma leaf_rename k f t h rho : rename_formula rho (leaf k f h t)=leaf k (fun j=>rename_term rho (f j)) (rename_term rho h) (rename_term rho t).
Proof. unfold leaf;cbn [rename_formula];rewrite keep_rename,profile_rename,result_rename;reflexivity. Qed.
Lemma leaf_subst k f t h sigma : subst_formula sigma (leaf k f h t)=leaf k (fun j=>subst_term sigma (f j)) (subst_term sigma h) (subst_term sigma t).
Proof. unfold leaf;cbn [subst_formula];rewrite keep_subst,profile_subst,result_subst;reflexivity. Qed.
Lemma at_rename k f h rho : rename_formula rho (at_height k f h)=at_height k (fun j=>rename_term rho (f j)) (rename_term rho h).
Proof. unfold at_height;rewrite all_block_rename,leaf_rename,up_rename;destruct k;unfold leaf,result,point,keep;rewrite !up_rename;reflexivity. Qed.
Lemma at_subst k f h sigma : subst_formula sigma (at_height k f h)=at_height k (fun j=>subst_term sigma (f j)) (subst_term sigma h).
Proof. unfold at_height;rewrite ArithmeticUniversalBlocks.block_subst,leaf_subst,lifted_up;destruct k;unfold leaf,result,point,keep;rewrite !lifted_up;reflexivity. Qed.
Lemma prop_inst k f h : inst h (property k f)=at_height k f h.
Proof. unfold property,inst;rewrite at_subst;destruct k;unfold at_height,leaf,result,point,keep;cbn beta;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma prop_next k f : subst_formula next_subst (property k f)=at_height k (fun j=>shift_term (f j)) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst;destruct k;unfold at_height,leaf,result,point,keep;cbn beta;rewrite !next_shift;reflexivity. Qed.
Lemma keep_bounded k f t : bounded (keep k f t).
Proof. destruct k;[constructor|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma result_bounded k f t h : bounded (result k f t h).
Proof.
 apply exists_bounded;apply bounded_and;[constructor|apply bounded_and;[constructor|]].
 apply bounded_and;[apply keep_bounded|apply bounded_and;[apply bounded_all,bounded_imp;[apply fact_bounded|constructor]|apply history_bounded]].
Qed.
Lemma property_bounded k f : bounded (property k f).
Proof. apply alls_bounded,bounded_imp;[apply keep_bounded|apply bounded_imp;[apply profile_bounded|apply result_bounded]]. Qed.

Definition possible M Q n t:=BEx M (fact (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0)).
Lemma possible_rename M Q n t rho : rename_formula rho (possible M Q n t)=
 possible (rename_term rho M) (rename_term rho Q) (rename_term rho n) (rename_term rho t).
Proof. unfold possible,BEx;cbn [rename_formula];rewrite fact_rename,!rename_shift;reflexivity. Qed.
Definition found G M Q n t u (HS:derives G (fact M Q n t u)) : derives G (possible M Q n t).
Proof.
 apply (ex_intro _ _ u);unfold inst;cbn [subst_formula];rewrite fact_subst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G Q (Succ M) Context [n;t;u] 2 HS)|exact HS].
Defined.
Definition choose G M Q n t : derives G (Or (terminal M Q n t) (possible M Q n t)).
Proof.
 eapply or_elim;[apply (classical G (possible M Q n t))|apply or_right,here|].
 apply or_left,all_intro,imp_intro,imp_intro.
 pose proof (renaming _ _ S (here G (Not (possible M Q n t)))) as Z;cbn [Not rename_formula] in Z;rewrite possible_rename in Z.
 eapply imp_elim;[do 2 apply under;exact Z|eapply found;apply here].
Defined.

Definition introduce G k f t h e l L (HP:derives G (point k f t h e l L))
 (BE:derives G (Le e (storage (f 0)))) : derives G (result k f t h).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as HH.
 eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>L|1=>l|_=>e end)).
 - intros [|[|[|i]]] Hi;try lia.
   + eapply ArithmeticNormalHistoryConstructors.table_storage;exact HH.
   + apply ArithmeticNormalHistoryConstructors.length_storage;eapply length_bound;exact HH.
   + exact BE.
 - rewrite point_subst,!ArithmeticLocalAssignments.assign_up;destruct k;unfold point,keep;rewrite !ArithmeticLocalAssignments.assign_up;exact HP.
Defined.

Definition stop G k f t h (HK:derives G (keep k f t)) (HP:derives G (profile (f 0) (f 1) (f 2) t h (f 3)))
 (HT:derives G (terminal (f 0) (f 1) (f 2) t)) : derives G (result k f t h).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as BT.
 eapply (introduce G k f t h t Zero t);[|apply ArithmeticNormalHistoryConstructors.length_storage;exact BT].
 apply and_intro;[apply zero|apply and_intro;[eapply current;exact HP|]].
 apply and_intro;[exact HK|apply and_intro;[exact HT|apply ArithmeticNormalHistoryConstructors.singleton;exact BT]].
Defined.
Definition prior G k f h t (HA:derives G (at_height k f h))
 (HK:derives G (keep k f t)) (HP:derives G (profile (f 0) (f 1) (f 2) t h (f 3))) : derives G (result k f t h).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G (f 0) _ (fun _=>t)
  (fun _ _=>and_left _ _ _ (and_right _ _ _ HP)) HA) as D.
 rewrite leaf_subst,!ArithmeticLocalAssignments.assign_up in D.
 destruct k;unfold leaf,result,point,keep in D;rewrite !ArithmeticLocalAssignments.assign_up in D;
 exact (imp_elim _ _ _ (imp_elim _ _ _ D HK) HP).
Defined.
Definition use_keep G k f t u (PR:derives G (preserves k f))
 (HK:derives G (keep k f t)) (HS:derives G (fact (f 0) (f 1) (f 2) t u))
 (BU:derives G (Le u (f 3))) : derives G (keep k f u).
Proof.
 pose (a:=fun i=>match i with 0=>u|_=>t end).
 assert (B:forall i,i<2->derives G (Le (a i) (f 0))).
 { intros [|[|i]] Hi;try lia;apply reflects;
 [exact (ArithmeticCheckerFacts.field_bound G (f 1) (Succ (f 0)) Context [f 2;t;u] 2 HS)|
  exact (ArithmeticCheckerFacts.field_bound G (f 1) (Succ (f 0)) Context [f 2;t;u] 1 HS)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (f 0) _ a B PR) as D;rewrite edge_subst in D.
 destruct k;unfold edge,keep in D;rewrite !ArithmeticLocalAssignments.assign_up in D;
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HK) HS) BU).
Defined.

Definition prepend_point G k f t u h e l L
 (HS:derives G (fact (f 0) (f 1) (f 2) t u))
 (HP:derives G (profile (f 0) (f 1) (f 2) t (Succ h) (f 3)))
 (D:derives G (point k f u h e l L)) (BE:derives G (Le e (storage (f 0)))) : derives G (result k f t (Succ h)).
Proof.
 pose proof (and_left _ _ _ D) as HL.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ D)))) as HH.
 pose proof (successor_monotone _ _ _ HL) as BL.
 eapply (introduce G k f t (Succ h) e (Succ l) (append (f 0) L l t));[|exact BE].
 apply and_intro;[exact BL|]. apply and_intro;[eapply and_left;eapply and_right;exact D|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact D|]. apply and_intro;[eapply and_left;do 3 eapply and_right;exact D|].
 eapply ArithmeticNormalHistoryConstructors.extend;[exact HH| |exact HS].
 eapply transitive;[exact BL|apply ArithmeticCallBounds.forget_successor;eapply and_left;exact HP].
Defined.
Definition prepend G k f t u h (HS:derives G (fact (f 0) (f 1) (f 2) t u))
 (HP:derives G (profile (f 0) (f 1) (f 2) t (Succ h) (f 3))) (D:derives G (result k f u h)) :
 derives G (result k f t (Succ h)).
Proof.
 pose proof (push 3 (storage (f 0)) G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS.
 pose proof (push 3 (storage (f 0)) G _ HP) as PP;unfold raise in PP;rewrite profile_rename in PP.
 unfold result in D;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D];unfold raise;rewrite result_rename.
 eapply (prepend_point _ k (fun j=>up 3 (f j)) (up 3 t) (up 3 u) (up 3 h) (Var 2) (Var 1) (Var 0));
 [apply under;exact PS|apply under;exact PP|apply here|].
 do 3 apply under. unfold up;rewrite <- storage_rename.
 replace (rename_term (fun i=>3+i) (storage (f 0))) with (shift_term (shift_term (shift_term (storage (f 0)))))
 by (unfold shift_term;rewrite !ArithmeticEquality.rename_term_comp; reflexivity). apply here.
Defined.
Definition contract G k f t u h (PR:derives G (preserves k f))
 (HI:derives G (at_height k f h)) (HK:derives G (keep k f t))
 (HP:derives G (profile (f 0) (f 1) (f 2) t (Succ h) (f 3)))
 (HS:derives G (fact (f 0) (f 1) (f 2) t u)) : derives G (result k f t (Succ h)).
Proof.
 pose proof (after_step _ _ _ _ _ _ _ _ HP HS) as PU.
 eapply prepend;[exact HS|exact HP|].
 eapply prior;[exact HI| |exact PU].
 eapply use_keep;[exact PR|exact HK|exact HS|eapply current;exact PU].
Defined.

Definition zero_height G k f t (HK:derives G (keep k f t)) (HP:derives G (profile (f 0) (f 1) (f 2) t Zero (f 3))) :
 derives G (result k f t Zero).
Proof.
 eapply stop;[exact HK|exact HP|]. apply all_intro,imp_intro,imp_intro.
 pose proof (renaming _ _ S HP) as PP;rewrite profile_rename in PP.
 eapply imp_elim;[apply (successor_impossible _ Zero)|].
 eapply reduction_positive;[do 2 apply under;exact PP|apply here].
Defined.
Definition zero_case G k f : derives G (at_height k f Zero).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (zero_height _ k (fun j=>up 1 (f j)) (Var 0));[apply under,here|apply here].
Defined.
Definition positive G k f t h (PR:derives G (preserves k f))
 (HI:derives G (at_height k f h)) (HK:derives G (keep k f t)) (HP:derives G (profile (f 0) (f 1) (f 2) t (Succ h) (f 3))) :
 derives G (result k f t (Succ h)).
Proof.
 eapply or_elim;[exact (choose G (f 0) (f 1) (f 2) t)|eapply stop;[apply under;exact HK|apply under;exact HP|apply here]|].
 pose proof (renaming _ _ S PR) as PPR;rewrite preserves_rename in PPR.
 pose proof (renaming _ _ S HI) as PI;rewrite at_rename in PI.
 pose proof (renaming _ _ S HK) as PK;rewrite keep_rename in PK.
 pose proof (renaming _ _ S HP) as PP;rewrite profile_rename in PP.
 eapply ex_elim;[apply here|]. unfold shift_formula;rewrite result_rename.
 eapply (contract _ k (fun j=>shift_term (f j)) (shift_term t) (Var 0) (shift_term h));
 [do 2 apply under;exact PPR|do 2 apply under;exact PI|do 2 apply under;exact PK|do 2 apply under;exact PP|eapply and_right;apply here].
Defined.
Definition advance G k f h (PR:derives G (preserves k f))
 (HI:derives G (at_height k f h)) : derives G (at_height k f (Succ h)).
Proof.
 pose proof (push 1 (f 0) G _ PR) as PP;unfold raise in PP;rewrite preserves_rename in PP.
 pose proof (push 1 (f 0) G _ HI) as PI;unfold raise in PI;rewrite at_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (positive _ k (fun j=>up 1 (f j)) (Var 0) (up 1 h));
 [do 2 apply under;exact PP|do 2 apply under;exact PI|apply under,here|apply here].
Defined.
Theorem construct G k f t h (PR:derives G (preserves k f)) (HK:derives G (keep k f t))
 (HP:derives G (profile (f 0) (f 1) (f 2) t h (f 3))) : derives G (result k f t h).
Proof.
 assert (D:derives G (All (property k f))).
 { apply induct;[apply property_bounded|rewrite prop_inst;apply zero_case|].
   pose proof (renaming _ _ S PR) as PP;rewrite preserves_rename in PP.
   apply all_intro,imp_intro;rewrite prop_next;eapply advance;[apply under;exact PP|apply here]. }
 pose proof (all_elim _ _ h D) as Z;rewrite prop_inst in Z;exact (prior G k f h t Z HK HP).
Qed.
Definition fields (M Q n V W R:term) (i:nat):=match i with 0=>M|1=>Q|2=>n|3=>V|4=>W|_=>R end.
Definition terminal_result M Q n t h V:=result Plain (fields M Q n V Zero Zero) t h.
Theorem terminal_endpoint G M Q n t h V (HP:derives G (profile M Q n t h V)) :
 derives G (terminal_result M Q n t h V).
Proof.
 unfold terminal_result;apply construct;[|apply eq_reflexivity|exact HP].
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro;apply eq_reflexivity.
Qed.

Definition scope_child G M Q n V B R C S D Z t u
 (MS:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MF:derives G (ArithmeticOriginalStepScopeSyntax.models C S M Q D Z))
 (BC:derives G (Le B C))
 (BR:derives G (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit V)) B))
 (BN:derives G (Le n V))
 (HT:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;t]))
 (HS:derives G (fact M Q n t u)) (BU:derives G (Le u V)) :
 derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;u]).
Proof.
 pose proof (ArithmeticModelCarrier.original_fact G B C R S Scope [n;t] BC MS
   (ArithmeticOriginalStepScopeSyntax.source_model G C S M Q D Z MF) HT) as ST.
 eapply (ArithmeticScopeModelRecovery.from_fields G D Z B R V n u);
 [exact (ArithmeticOriginalStepScopeSyntax.target_model G C S M Q D Z MF)|exact MS|exact BR|
  exact (ArithmeticOriginalStepScope.preserve G C S M Q D Z n t u MF ST HS)|exact BN|exact BU].
Defined.
Definition scope_preserved G M Q n V B R C S D Z
 (MS:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MF:derives G (ArithmeticOriginalStepScopeSyntax.models C S M Q D Z))
 (BC:derives G (Le B C))
 (BR:derives G (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit V)) B))
 (BN:derives G (Le n V)) : derives G (preserves Scoped (fields M Q n V B R)).
Proof.
 pose proof (push 2 M G _ MS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
 pose proof (push 2 M G _ MF) as PF;unfold raise in PF;rewrite ArithmeticOriginalStepScopeSyntax.models_rename in PF.
 pose proof (push 2 M G _ BC) as PC.
 pose proof (push 2 M G _ BR) as PR;unfold raise in PR;cbn [rename_formula] in PR;
 rewrite ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename in PR.
 pose proof (push 2 M G _ BN) as PN.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply scope_child;[do 3 apply under;exact PS|do 3 apply under;exact PF|do 3 apply under;exact PC|
 do 3 apply under;exact PR|do 3 apply under;exact PN|do 2 apply under;apply here|apply under,here|apply here].
Defined.

Import ArithmeticNormalChoiceBounds.ArithmeticNormalChoiceBounds.
Definition normal_fact B N n e:=ArithmeticNormalizedFacts.fact N (Succ (limit B)) ArithmeticNormalizedProgram.Normal [n;e].
Lemma normal_fact_rename B N n e f : rename_formula f (normal_fact B N n e)=
 normal_fact (rename_term f B) (rename_term f N) (rename_term f n) (rename_term f e).
Proof. unfold normal_fact;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma normal_fact_subst B N n e f : subst_formula f (normal_fact B N n e)=
 normal_fact (subst_term f B) (subst_term f N) (subst_term f n) (subst_term f e).
Proof. unfold normal_fact,ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Definition reject_choice_step G B R A O J K D U N F M Q n e v
 (MC:derives G (ArithmeticNormalChoiceModels.models B R A O J K D U N F))
 (MO:derives G (ArithmeticOriginalStepProgram.model M U (Succ (syntax B)) Q))
 (HL:derives G (Le (limit B) M)) (HT:derives G (terminal M Q n e))
 (HF:derives G (ArithmeticNormalStepProgram.fact (limit B) F ArithmeticNormalStepProgram.Step [n;e;v])) :
 derives G Bot.
Proof.
 eapply (exclude G M Q n e v HT).
 eapply (ArithmeticNormalOriginal.translate G (limit B) U (Succ (syntax B)) N (limit B) F M Q n e v);
 [exact (ArithmeticNormalChoiceModels.normal G B R A O J K D U N F MC)|
 exact (ArithmeticNormalChoiceModels.step G B R A O J K D U N F MC)|exact MO|exact HF|
 eapply transitive;[exact (ArithmeticStepBridgeBounds.normal_bound G (limit B) F n e v HF)|exact HL]].
Defined.
Definition normal_from_terminal G B R A O J K D U N F M Q n e
 (MC:derives G (ArithmeticNormalChoiceModels.models B R A O J K D U N F))
 (MO:derives G (ArithmeticOriginalStepProgram.model M U (Succ (syntax B)) Q))
 (HL:derives G (Le (limit B) M)) (HS:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;e]))
 (HT:derives G (terminal M Q n e)) : derives G (normal_fact B N n e).
Proof.
 pose proof (renaming _ _ S MC) as PC;rewrite ArithmeticNormalChoiceModels.models_rename in PC.
 pose proof (renaming _ _ S MO) as PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO;
 cbn [rename_term] in PO;rewrite syntax_rename in PO.
 pose proof (renaming _ _ S HL) as PL;cbn [rename_formula] in PL;rewrite limit_rename in PL.
 pose proof (renaming _ _ S HT) as PT;rewrite terminal_rename in PT.
 eapply or_elim;[exact (ArithmeticNormalChoice.select G B R A O J K D U N F n e MC HS)|apply here|apply false_elim].
 eapply ex_elim;[apply here|].
 eapply reject_choice_step;[do 2 apply under;exact PC|do 2 apply under;exact PO|do 2 apply under;exact PL|
 do 2 apply under;exact PT|do 2 eapply and_right;apply here].
Defined.

Definition normal_point M Q n t h V B R N e l L :=
 And (point Scoped (fields M Q n V B R) t h e l L) (normal_fact B N n e).
Definition normal_result M Q n t h V B R N :=
 ArithmeticBoundedQuantifierBlocks.exists_block 3 (storage M)
 (normal_point (up 3 M) (up 3 Q) (up 3 n) (up 3 t) (up 3 h) (up 3 V)
  (up 3 B) (up 3 R) (up 3 N) (Var 2) (Var 1) (Var 0)).
Lemma normal_result_rename M Q n t h V B R N f : rename_formula f (normal_result M Q n t h V B R N)=
 normal_result (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f h)
 (rename_term f V) (rename_term f B) (rename_term f R) (rename_term f N).
Proof. unfold normal_result;rewrite ArithmeticBoundedClauseSyntax.block_rename,storage_rename;
 unfold normal_point;cbn [rename_formula];rewrite point_rename,normal_fact_rename;
 unfold point,keep;cbn [fields];rewrite !up_rename;reflexivity. Qed.
Definition introduce_normal G M Q n t h V B R N e l L
 (HP:derives G (point Scoped (fields M Q n V B R) t h e l L))
 (HN:derives G (normal_fact B N n e)) (BE:derives G (Le e (storage M))) :
 derives G (normal_result M Q n t h V B R N).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as HH.
 eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>L|1=>l|_=>e end)).
 - intros [|[|[|i]]] Hi;try lia.
   + eapply ArithmeticNormalHistoryConstructors.table_storage;exact HH.
   + apply ArithmeticNormalHistoryConstructors.length_storage;eapply length_bound;exact HH.
   + exact BE.
 - unfold normal_point;cbn [subst_formula];rewrite point_subst,normal_fact_subst.
   unfold point,keep;cbn [fields];rewrite !ArithmeticLocalAssignments.assign_up;exact (and_intro _ _ _ HP HN).
Defined.

Theorem normal_endpoint G M Q n t h V B R A O J K D U N F C Z
 (MC:derives G (ArithmeticNormalChoiceModels.models B R A O J K D U N F))
 (MP:derives G (ArithmeticOriginalStepScopeSyntax.models (syntax B) U M Q C Z))
 (HL:derives G (Le (limit B) M))
 (BR:derives G (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit V)) B))
 (BN:derives G (Le n V))
 (HS:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;t]))
 (HP:derives G (profile M Q n t h V)) : derives G (normal_result M Q n t h V B R N).
Proof.
 pose proof (scope_preserved G M Q n V B R (syntax B) U C Z
   (ArithmeticNormalChoiceModels.original G B R A O J K D U N F MC) MP
   (ArithmeticNormalChoiceModels.source_output G B R A O J K D U N F MC) BR BN) as PR.
 pose proof (construct G Scoped (fields M Q n V B R) t h PR HS HP) as HR.
 pose proof (ArithmeticOriginalStepScopeSyntax.step_model G (syntax B) U M Q C Z MP) as MO.
 pose proof (push 3 (storage M) G _ MC) as PC;unfold raise in PC;rewrite ArithmeticNormalChoiceModels.models_rename in PC.
 pose proof (push 3 (storage M) G _ MO) as PO;unfold raise in PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO;
 cbn [rename_term] in PO;rewrite syntax_rename in PO.
 pose proof (push 3 (storage M) G _ HL) as PL;unfold raise in PL;cbn [rename_formula] in PL;rewrite limit_rename in PL.
 unfold result in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite normal_result_rename.
 eapply (introduce_normal _ _ _ _ _ _ _ _ _ _ (Var 2) (Var 1) (Var 0));[apply here| |].
 - eapply normal_from_terminal;[apply under;exact PC|apply under;exact PO|apply under;exact PL|
   eapply and_left;do 2 eapply and_right;apply here|eapply and_left;do 3 eapply and_right;apply here].
 - do 3 apply under;rewrite <- storage_rename.
   replace (rename_term (fun i=>3+i) (storage M)) with (shift_term (shift_term (shift_term (storage M))))
   by (unfold shift_term;rewrite !ArithmeticEquality.rename_term_comp;reflexivity). apply here.
Qed.

Definition terminal_sentence:=ArithmeticQuantifierBlocks.alls 6
 (Imp (profile (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
  (terminal_result (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Theorem universal_terminal : derives [] terminal_sentence.
Proof. do 6 apply all_intro;apply imp_intro,terminal_endpoint,here. Qed.

Definition normal_sentence:=ArithmeticQuantifierBlocks.alls 18
 (let M:=Var 17 in let Q:=Var 16 in let n:=Var 15 in let t:=Var 14 in let h:=Var 13 in let V:=Var 12 in
  let B:=Var 11 in let R:=Var 10 in let A:=Var 9 in let O:=Var 8 in let J:=Var 7 in let K:=Var 6 in
  let D:=Var 5 in let U:=Var 4 in let N:=Var 3 in let F:=Var 2 in let C:=Var 1 in let Z:=Var 0 in
  Imp (ArithmeticNormalChoiceModels.models B R A O J K D U N F)
  (Imp (ArithmeticOriginalStepScopeSyntax.models (syntax B) U M Q C Z) (Imp (Le (limit B) M)
  (Imp (Le (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit V)) B) (Imp (Le n V)
  (Imp (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;t]) (Imp (profile M Q n t h V)
    (normal_result M Q n t h V B R N)))))))).
Theorem universal_normal : derives [] normal_sentence.
Proof. do 18 apply all_intro;do 7 apply imp_intro;eapply normal_endpoint;
 [do 6 apply under|do 5 apply under|do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here. Qed.

End ArithmeticProfileEndpoint.
Print Assumptions ArithmeticProfileEndpoint.construct.
Print Assumptions ArithmeticProfileEndpoint.terminal_endpoint.
Print Assumptions ArithmeticProfileEndpoint.normal_endpoint.
Print Assumptions ArithmeticProfileEndpoint.universal_terminal.
Print Assumptions ArithmeticProfileEndpoint.universal_normal.
