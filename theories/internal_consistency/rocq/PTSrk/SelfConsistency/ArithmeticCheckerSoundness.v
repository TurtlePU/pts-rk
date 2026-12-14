(** Every finite arithmetic computation of the fixed checker has its claimed
    original-source meaning. This theorem uses no normalization result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticHornProofs
 ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerLeaves
 ArithmeticCheckerTransforms ArithmeticCheckerRuleSoundness ArithmeticCheckerStructure.
Import ListNotations.
Module ArithmeticCheckerSoundness.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerMeaning.ArithmeticCheckerMeaning ArithmeticCheckerLeaves.ArithmeticCheckerLeaves
 ArithmeticCheckerTransforms.ArithmeticCheckerTransforms ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness
 ArithmeticCheckerStructure.ArithmeticCheckerStructure.
Theorem primitive_clauses_valid:Forall clause_valid primitives.
Proof.
 unfold primitives.
 apply Forall_cons;[exact positive_one_valid|].
 apply Forall_cons;[exact positive_even_valid|].
 apply Forall_cons;[exact positive_odd_valid|].
 apply Forall_cons;[exact natural_zero_valid|].
 apply Forall_cons;[exact natural_positive_valid|].
 apply Forall_cons;[exact scope_sort_valid|].
 apply Forall_cons;[exact scope_variable_valid|].
 apply Forall_cons;[exact scope_pi_valid|].
 apply Forall_cons;[exact scope_lambda_valid|].
 apply Forall_cons;[exact scope_application_valid|].
 apply Forall_cons;[exact context_empty_valid|].
 apply Forall_cons;[exact context_extend_valid|].
 apply Forall_cons;[exact shift_sort_valid|].
 apply Forall_cons;[exact shift_below_valid|].
 apply Forall_cons;[exact shift_above_valid|].
 apply Forall_cons;[apply shift_binder_valid;auto|].
 apply Forall_cons;[apply shift_binder_valid;auto|].
 apply Forall_cons;[exact shift_application_valid|].
 apply Forall_cons;[exact subst_sort_valid|].
 apply Forall_cons;[exact subst_below_valid|].
 apply Forall_cons;[exact subst_selected_valid|].
 apply Forall_cons;[exact subst_above_valid|].
 apply Forall_cons;[apply subst_binder_valid;auto|].
 apply Forall_cons;[apply subst_binder_valid;auto|].
 apply Forall_cons;[exact subst_application_valid|].
 apply Forall_cons;[exact lookup_zero_valid|].
 apply Forall_cons;[exact lookup_successor_valid|].
 apply Forall_cons;[exact maximum_left_valid|].
 apply Forall_cons;[exact maximum_right_valid|].
 constructor.
Qed.
Theorem program_valid:Forall clause_valid program.
Proof.
 unfold program;rewrite !Forall_app;split;[|split;[|split]].
 - repeat (apply Forall_cons;[first[exact tree_node_valid|exact children_nil_valid|exact children_cons_valid|exact binary_pair_valid|exact code_bridge_valid|exact proof_query_valid|exact bottom_query_valid]|]);constructor.
 - apply Forall_forall;intros c HC;apply in_map_iff in HC as[t[<- HT]];apply binary_atom_valid.
 - exact primitive_clauses_valid.
 - exact rule_clauses_valid.
Qed.
Theorem program_sound:
 (forall x,derived program x->correct x)/\
 (forall xs,derived_list program xs->Forall correct xs).
Proof.
 apply proofs_induction.
 - intros c v HC HG HP IH;pose proof program_valid as HV;apply Forall_forall with(x:=c)in HV;[|exact HC].
   apply HV;[exact HG|].
   apply Forall_forall;intros t HT;apply Forall_forall with(x:=term_value v t)in IH;[exact IH|apply in_map,HT].
 - constructor.
 - intros x xs HD IH HL IL;constructor;assumption.
Qed.
Theorem opcode_sound op args:derived program(call op args)->meaning op args.
Proof. intro H;apply correct_call,(proj1 program_sound),H. Qed.
End ArithmeticCheckerSoundness.
Print Assumptions ArithmeticCheckerSoundness.opcode_sound.
