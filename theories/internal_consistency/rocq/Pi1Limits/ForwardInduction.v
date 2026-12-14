(** Membership induction by H Separation on a single, arbitrary H formula
    and the literal bounded regularity formula supplied by the hierarchy proof. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Pi1Limits Require Import ForwardDeduction.
Import ListNotations.
Unset Implicit Arguments.

Definition regularity :=
 All (Imp (subset (Var 0) (Var 1))
   (Imp (Ex (mem (Var 0) (Var 1)))
     (Ex (And (mem (Var 0) (Var 1))
       (All (Imp (mem (Var 0) (Var 1)) (Not (mem (Var 0) (Var 2))))))))).
Definition at_index p n := h_instance p [Var n].
Definition progressive p :=
 All (Imp (mem (Var 0) (Var 1))
   (Imp (All (Imp (mem (Var 0) (Var 2))
                   (Imp (mem (Var 0) (Var 1)) (at_index p 0))))
        (at_index p 0))).
Definition throughout p := All (Imp (mem (Var 0) (Var 1)) (at_index p 0)).

Lemma separate p (wp:formula_wf TH p=true) (sp:scoped 1 p=true) :
 Provable TH (Ex (All (Iff (mem (Var 0) (Var 1))
              (And (mem (Var 0) (Var 2)) (Not (at_index p 0)))))).
Proof.
 replace (at_index p 0) with (ren (up_ren S) (at_index p 0))
   by (unfold at_index;rewrite h_instance_ren by exact sp;reflexivity).
 apply D_Ax with (a:=HSep (Var 0) (Not (at_index p 0))).
 unfold axiom_formula,raw_axiom,guard,separation_formula.
 cbn [is_h Ex Iff And mem ren term_wf formula_wf ren_term].
 unfold at_index. rewrite h_instance_ren by exact sp.
 cbn [map ren_term].
 rewrite h_instance_language by first [exact wp | repeat constructor].
 reflexivity.
Qed.

Theorem within p (wp:formula_wf TH p=true) (sp:scoped 1 p=true)
 (reg:Provable TH regularity) :
 Provable TH (Imp (progressive p) (throughout p)).
Proof.
 apply h_context_empty_provable. unfold progressive,throughout,at_index.
 intro_h step.
 bring (separate p wp sp) separated.
 unfold at_index in separated. open_h separated spec.
 (* The counterexample subset is variable 0; its ambient set is variable 1. *)
 claim inc (subset (Var 0) (Var 1)).
 { unfold subset. all_h. intro_h belongs. use_at spec 0 spec0.
   exact (mmc_and_left (HC_mp (mmc_iff_left spec0) belongs)). }
 bring (@h_provable_renaming _ (fun _=>1) reg) regular.
 unfold regularity in regular. normalize_h_in regular.
 use_at regular 0 minimal. clear regular.
 pose proof (HC_mp minimal inc) as choose_min. clear minimal inc.
 all_h. intro_h belongs. raa_h bad.
 claim nonempty (Ex (mem (Var 0) (Var 2))).
 { at_var 0. use_at spec 0 spec0. exact (HC_mp (mmc_iff_right spec0) (pair belongs bad)). }
 pose proof (HC_mp choose_min nonempty) as found. clear nonempty choose_min.
 open_h found least_pair.
 pose proof (mmc_and_left least_pair) as bad_member. pose proof (mmc_and_right least_pair) as least.
 use_at spec 0 spec0. pose proof (HC_mp (mmc_iff_left spec0) bad_member) as unpack.
 pose proof (mmc_and_left unpack) as ambient. pose proof (mmc_and_right unpack) as fails.
 use_at step 0 step0.
 eapply mmc_contradiction;[|exact fails|reflexivity].
 eapply HC_mp;[exact (HC_mp step0 ambient)|].
 all_h. intro_h inside. intro_h smaller. raa_h fails_here.
 use_at spec 0 child. use_at least 0 exclude.
 exact (mmc_contradiction h_false (HC_mp (mmc_iff_right child) (pair inside fails_here))
                          (HC_mp exclude smaller) eq_refl).
Qed.
Print Assumptions within.

Definition members p := All (Imp (mem (Var 0) (Var 1)) (at_index p 0)).
Definition step_formula p := All (Imp (members p) (at_index p 0)).
Definition transitive_at n :=
 All (Imp (mem (Var 0) (Var (S n))) (subset (Var 0) (Var (S n)))).

Theorem at_transitive p (wp:formula_wf TH p=true) (sp:scoped 1 p=true)
 (reg:Provable TH regularity) (step:Provable TH (step_formula p)) :
 Provable TH (Imp (transitive_at 0) (at_index p 0)).
Proof.
 apply h_context_empty_provable. unfold transitive_at,at_index. intro_h trans.
 bring (within p wp sp reg) induction_rule.
 unfold progressive,throughout,at_index in induction_rule.
 bring step progress_at. unfold step_formula,members,at_index in progress_at.
 use_at progress_at 0 top. eapply HC_mp;[exact top|].
 eapply HC_mp;[exact induction_rule|].
 all_h. intro_h lower. intro_h bounded_ih.
 use_at progress_at 0 current. eapply HC_mp;[exact current|].
 use_at trans 0 through. pose proof (HC_mp through lower) as sub.
 all_h. intro_h before. use_at bounded_ih 0 ih. use_at sub 0 sub0.
 exact (HC_mp (HC_mp ih (HC_mp sub0 before)) before).
Qed.
Print Assumptions at_transitive.
