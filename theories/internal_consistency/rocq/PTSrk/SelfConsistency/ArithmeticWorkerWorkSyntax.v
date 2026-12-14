(** One bounded induction predicate for all three original worker phases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticHereditaryFacts
 ArithmeticWorkerWorkProgram ArithmeticWorkerWorkPhase ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds ArithmeticWorkerWorkFacts.
Module ArithmeticWorkerWorkSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget
 ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts.

Definition phase op V xs:=match op with
 |Replace=>ArithmeticWorkerWorkPhase.replacement V (nth 0 xs Zero) (nth 3 xs Zero)
 |Apply=>ArithmeticWorkerWorkPhase.application V (nth 0 xs Zero)
 |Substitute=>ArithmeticWorkerWorkPhase.substitution V (nth 0 xs Zero) (nth 3 xs Zero) end.
Definition fields op:=match op with Replace|Apply=>[Var 0;Var 1;Var 2;Var 3;Var 4]
 |Substitute=>[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] end.
Lemma nth_subst xs : forall i f,nth i (map (subst_term f) xs) Zero=subst_term f (nth i xs Zero).
Proof. induction xs;intros [|i] f;cbn [nth map subst_term];auto. Qed.
Lemma phase_rename op V xs f : rename_term f (phase op V xs)=phase op (rename_term f V) (map (rename_term f) xs).
Proof. destruct op;unfold phase;rewrite !nth_rename;reflexivity. Qed.
Lemma phase_subst op V xs f : subst_term f (phase op V xs)=phase op (subst_term f V) (map (subst_term f) xs).
Proof. destruct op;unfold phase;rewrite !nth_subst;reflexivity. Qed.
Definition result V U T op xs:=BEx (budget (phase op V xs))
 (fact (shift_term T) (Succ (shift_term U)) op (map shift_term xs) (Var 0)).
Lemma result_bounded V U T op xs : bounded (result V U T op xs).
Proof. apply bounded_ex,fact_bounded. Qed.
Lemma result_rename V U T op xs f : rename_formula f (result V U T op xs)=
 result (rename_term f V) (rename_term f U) (rename_term f T) op (map (rename_term f) xs).
Proof.
 unfold result,BEx;cbn [rename_formula rename_term];rewrite fact_rename,!rename_shift,budget_rename,phase_rename.
 assert (E:map (rename_term (lift_rename f)) (map shift_term xs)=map shift_term (map (rename_term f) xs)).
 { rewrite !map_map;apply map_ext;intro x;apply rename_shift. }
 rewrite E;cbn [rename_term];rewrite !rename_shift;reflexivity.
Qed.
Lemma result_subst V U T op xs f : subst_formula f (result V U T op xs)=
 result (subst_term f V) (subst_term f U) (subst_term f T) op (map (subst_term f) xs).
Proof.
 unfold result,BEx;cbn [subst_formula subst_term];rewrite fact_subst,!lift_shift,budget_subst,phase_subst.
 assert (E:map (subst_term (lift_subst f)) (map shift_term xs)=map shift_term (map (subst_term f) xs)).
 { rewrite !map_map;apply map_ext;intro x;apply lift_shift. }
 rewrite E;cbn [subst_term];rewrite !lift_shift;reflexivity.
Qed.
Definition introduce G V U T op xs w (HB:derives G (Le w (budget (phase op V xs))))
 (HF:derives G (fact T (Succ U) op xs w)) : derives G (result V U T op xs).
Proof.
 apply (ex_intro _ _ w);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite fact_subst.
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 replace (map (subst_term (replace_zero w)) (map shift_term xs)) with xs.
 - apply and_intro;assumption.
 - symmetry;rewrite map_map;transitivity (map (fun x=>x) xs);
   [apply map_ext;intro x;apply instantiate_shift_term|apply map_id].
Defined.
Definition source_fact V R op xs:=ArithmeticHereditaryFacts.fact R (Succ V) (original op) xs.
Lemma source_fact_rename V R op xs f : rename_formula f (source_fact V R op xs)=
 source_fact (rename_term f V) (rename_term f R) op (map (rename_term f) xs).
Proof. apply ArithmeticHereditaryFacts.fact_rename. Qed.
Lemma source_fact_subst V R op xs f : subst_formula f (source_fact V R op xs)=
 source_fact (subst_term f V) (subst_term f R) op (map (subst_term f) xs).
Proof. apply ArithmeticCheckerFacts.fact_subst. Qed.
Definition point V R U T op p xs:=Imp (Le (phase op V xs) p)
 (Imp (source_fact V R op xs) (result V U T op xs)).
Lemma point_bounded V R U T op p xs : bounded (point V R U T op p xs).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticHereditaryFacts.fact_bounded|apply result_bounded]]. Qed.
Lemma point_rename V R U T op p xs f : rename_formula f (point V R U T op p xs)=
 point (rename_term f V) (rename_term f R) (rename_term f U) (rename_term f T) op (rename_term f p) (map (rename_term f) xs).
Proof. unfold point;cbn [rename_formula];rewrite phase_rename,source_fact_rename,result_rename;reflexivity. Qed.
Lemma point_subst V R U T op p xs f : subst_formula f (point V R U T op p xs)=
 point (subst_term f V) (subst_term f R) (subst_term f U) (subst_term f T) op (subst_term f p) (map (subst_term f) xs).
Proof. unfold point;cbn [subst_formula];rewrite phase_subst,source_fact_subst,result_subst;reflexivity. Qed.
Definition at_op V R U T op p:=alls (arity op) V
 (point (up (arity op) V) (up (arity op) R) (up (arity op) U) (up (arity op) T) op (up (arity op) p) (fields op)).
Lemma at_bounded V R U T op p : bounded (at_op V R U T op p).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename V R U T op p f : rename_formula f (at_op V R U T op p)=
 at_op (rename_term f V) (rename_term f R) (rename_term f U) (rename_term f T) op (rename_term f p).
Proof. unfold at_op;rewrite all_block_rename,point_rename,!up_rename;destruct op;reflexivity. Qed.
Lemma at_subst V R U T op p f : subst_formula f (at_op V R U T op p)=
 at_op (subst_term f V) (subst_term f R) (subst_term f U) (subst_term f T) op (subst_term f p).
Proof. unfold at_op;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;destruct op;reflexivity. Qed.
Definition joint V R U T p:=And (at_op V R U T Replace p) (And (at_op V R U T Apply p) (at_op V R U T Substitute p)).
Definition property V R U T:=joint (shift_term V) (shift_term R) (shift_term U) (shift_term T) (Var 0).
Lemma joint_bounded V R U T p : bounded (joint V R U T p).
Proof. apply bounded_and;[apply at_bounded|apply bounded_and;apply at_bounded]. Qed.
Lemma joint_rename V R U T p f : rename_formula f (joint V R U T p)=
 joint (rename_term f V) (rename_term f R) (rename_term f U) (rename_term f T) (rename_term f p).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst V R U T p f : subst_formula f (joint V R U T p)=
 joint (subst_term f V) (subst_term f R) (subst_term f U) (subst_term f T) (subst_term f p).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst V R U T p : inst p (property V R U T)=joint V R U T p.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V R U T f : rename_formula (lift_rename f) (property V R U T)=
 property (rename_term f V) (rename_term f R) (rename_term f U) (rename_term f T).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V R U T : past (property V R U T)=
 before (property (shift_term V) (shift_term R) (shift_term U) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Lemma assigned_fields op xs (HL:length xs=arity op) :
 map (subst_term (assign (arity op) (fun i=>nth i xs Zero))) (fields op)=xs.
Proof. destruct op;destruct xs as [|a [|b [|c [|d [|e xs]]]]];try discriminate;
 destruct xs;try discriminate;try reflexivity;destruct xs;try discriminate;reflexivity. Qed.
Definition use_at G V R U T op p xs (HL:length xs=arity op)
 (HA:derives G (at_op V R U T op p)) (HP:derives G (Le (phase op V xs) p))
 (HF:derives G (source_fact V R op xs)) : derives G (result V U T op xs).
Proof.
 pose proof (assigned (arity op) G V _ (fun i=>nth i xs Zero)
   (fun i Hi=>ArithmeticWorkerWorkBounds.source_field G V R op xs i HF) HA) as K.
 rewrite point_subst,!assign_up,assigned_fields in K by exact HL.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HP) HF).
Defined.
Definition prior G V R U T op p xs (HL:length xs=arity op)
 (HP:derives G (before (property V R U T) p))
 (HLt:derives G (Le (Succ (phase op V xs)) p)) (HF:derives G (source_fact V R op xs)) :
 derives G (result V U T op xs).
Proof.
 pose proof (use_row G _ p (phase op V xs) HP HLt) as K;rewrite property_inst in K.
 eapply use_at;[exact HL| |apply reflexive|exact HF].
 destruct op;[eapply and_left|eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact K.
Defined.
End ArithmeticWorkerWorkSyntax.
