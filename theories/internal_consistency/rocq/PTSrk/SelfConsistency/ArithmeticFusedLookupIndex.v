(** The literal lookup in a checked context always names an in-range index.
    The successor lookup recurses on its strictly smaller context code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticSuccessorDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors
 ArithmeticContextViews ArithmeticLookupCases.
Module ArithmeticFusedLookupIndex.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLookupCases.ArithmeticLookupCases.
Local Abbreviation ctx B R n g:=(fact R (Succ B) Context [n;g]).
Local Abbreviation get B R g i t:=(fact R (Succ B) Lookup [g;i;t]).
Definition point B R g n i t:=Imp (ctx B R n g) (Imp (get B R g i t) (Le (Succ i) n)).
Definition row B R g:=alls 3 B (point (up 3 B) (up 3 R) (up 3 g) (Var 2) (Var 1) (Var 0)).
Definition property B R:=row (shift_term B) (shift_term R) (Var 0).
Lemma row_ren B R g f:rename_formula f (row B R g)=row (rename_term f B) (rename_term f R) (rename_term f g).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;unfold point;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_sub B R g n i t s:subst_formula s (point B R g n i t)=point (subst_term s B) (subst_term s R) (subst_term s g) (subst_term s n) (subst_term s i) (subst_term s t).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma row_sub B R g s:subst_formula s (row B R g)=row (subst_term s B) (subst_term s R) (subst_term s g).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma inst_property B R g:inst g (property B R)=row B R g.
Proof. unfold property,inst;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren B R f:rename_formula (lift_rename f) (property B R)=property (rename_term f B) (rename_term f R).
Proof. unfold property;rewrite row_ren,!rename_shift;reflexivity. Qed.
Lemma past_property B R:past (property B R)=before (property (shift_term B) (shift_term R)) (Var 0).
Proof. unfold past,insert;rewrite prop_ren;reflexivity. Qed.
Definition use G B R g n i t (H:derives G (row B R g)) (C:derives G (ctx B R n g)) (T:derives G (get B R g i t)):derives G (Le (Succ i) n).
Proof.
 pose (f:=fun z:nat=>match z with 0=>t|1=>i|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (f z) B)).
 { intros [|[|[|z]]] Z;try lia;apply reflects;first [exact (field_bound _ _ _ Lookup [g;i;t] 2 T)|exact (field_bound _ _ _ Lookup [g;i;t] 1 T)|exact (field_bound _ _ _ Context [n;g] 0 C)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 _ _ _ f HB H) as U;rewrite point_sub,!ArithmeticLocalAssignments.assign_up in U.
 exact (imp_elim _ _ _ (imp_elim _ _ _ U C) T).
Defined.
Definition parent B R g j:=BAll B (Imp (ctx (shift_term B) (shift_term R) (Var 0) (shift_term g)) (Le (shift_term j) (Var 0))).
Definition parent_succ G B R g i t (H:derives G (row B R g)) (T:derives G (get B R g i t)):derives G (parent B R g (Succ i)).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite row_ren in HH. pose proof (renaming _ _ Datatypes.S T) as TT;rewrite fact_rename in TT.
 apply all_intro,imp_intro,imp_intro;eapply use;[relax HH|apply here|relax TT]. Defined.
Definition extension G B R n g a j (M:derives G (model B R (Succ B))) (C:derives G (ctx B R n (binary GExtend g a)))
 (H:derives G (parent B R g j)):derives G (Le (Succ j) n).
Proof. pose proof (fresh_all _ _ H) as HH.
 eapply ex_elim;[exact (ArithmeticContextViews.context_children _ B R n g a M C)|].
 eapply right_equality;[apply symmetry;eapply and_left;eapply and_right;apply here|apply ArithmeticSuccessorDeductions.successor_monotone].
 eapply imp_elim;[eapply imp_elim;[apply under;exact HH|eapply and_left;apply here]|eapply and_left;do 2 eapply and_right;apply here].
Defined.
Definition clause_step G step B R n g i t (M:derives G (model B R (Succ B))) (H:derives G (before (property B R) g)) (C:derives G (ctx B R n g)):
 branch (clause step) G B R (Succ B) (invoke Lookup [g;i;t]) (Le (Succ i) n).
Proof.
 pose (k:=local_count (clause step));pose proof (push k B _ _ M) as MM;unfold raise in MM;rewrite model_rename in MM.
 pose proof (push k B _ _ H) as HH;unfold raise in HH;rewrite before_rename,prop_ren in HH.
 pose proof (push k B _ _ C) as CC;unfold raise in CC;rewrite fact_rename in CC.
 unfold branch,raise;cbn [rename_formula rename_term].
 match goal with |-derives ?J _=>
 pose proof (ArithmeticClauseArguments.argument J (clause step) R (Succ B) Lookup [binary GExtend (Var 0) (Var 1);index step;output step] [g;i;t] 0 (head_exact step) (here _ _)) as code;
 pose proof (ArithmeticClauseArguments.argument J (clause step) R (Succ B) Lookup [binary GExtend (Var 0) (Var 1);index step;output step] [g;i;t] 1 (head_exact step) (here _ _)) as idx end.
 cbn [nth] in code,idx; eapply left_equality;[apply ArithmeticEquality.successor;exact idx|].
 eapply (extension _ (up k B) (up k R) (up k n) (Var 0) (Var 1) (index step));[apply under;exact MM|eapply two_equal;[apply eq_reflexivity|apply symmetry;exact code|apply under;exact CC]|].
 destruct step.
 - eapply parent_succ;[|exact (lookup_premise _ R (Succ B) (invoke Lookup [g;i;t]) (here _ _))].
   pose proof (ArithmeticPrefixRules.use_row _ _ _ _ (under _ _ _ HH) (right_equality _ _ _ _ code (ArithmeticBinaryConstructors.first_bound _ _ _ _))) as IH;rewrite inst_property in IH;exact IH.
 - apply all_intro,imp_intro,imp_intro,zero.
Defined.
Definition step G B R g (M:derives G (model B R (Succ B))) (H:derives G (before (property B R) g)):derives G (row B R g).
Proof. pose proof (push 3 B _ _ M) as MM;unfold raise in MM;rewrite model_rename in MM. pose proof (push 3 B _ _ H) as HH;unfold raise in HH;rewrite before_rename,prop_ren in HH.
 apply introduce,imp_intro,imp_intro;unfold point;eapply checker;[|relax MM|eapply and_left;apply here|eapply and_right;apply here].
 lazymatch goal with |-branches _ ?C ?L ?U ?l ?z ?w=>change (branches [clause false;clause true] C L U l z w) end;split;[eapply clause_step;[relax MM|relax HH|apply under,here]|split;[eapply clause_step;[relax MM|relax HH|apply under,here]|exact tt]].
Defined.
Definition bound G B R n g i t (M:derives G (model B R (Succ B))) (C:derives G (ctx B R n g)) (T:derives G (get B R g i t)):derives G (Le (Succ i) n).
Proof.
 assert (H:derives G (All (property B R))).
 { apply ArithmeticStrongInduction.course_of_values;[apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]|].
   pose proof (renaming _ _ Datatypes.S M) as MM;rewrite model_rename in MM;apply all_intro,imp_intro;apply step;[apply under;exact MM|rewrite <-past_property;apply here].
 }
 pose proof (all_elim _ _ g H) as W;rewrite inst_property in W;exact (use _ B R g n i t W C T).
Defined.
End ArithmeticFusedLookupIndex.
Print Assumptions ArithmeticFusedLookupIndex.bound.
