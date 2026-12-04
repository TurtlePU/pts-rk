(** A term is observable when some finite original table and some finite
    observer table support the probe. The witnesses, including both widths,
    may change across conversion. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticNumericConstructors ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticFormulaActions
 ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments ArithmeticHornModelSubstitution
 ArithmeticLeastModelSubstitution ArithmeticRelativeHornActions ArithmeticDigitSubstitution ArithmeticFormulaSubstitution
 ArithmeticEquality ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticDomainSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ManuscriptArithmeticTerminal Require Import FreshTest FreshTable SortObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition supports W R V H t :=
 And (ArithmeticCheckerFacts.model W R (Succ W)) (And (fact R (Succ W) Natural [nc 0;Zero])
 (And (ObservationProgram.model V R (Succ W) H) (FreshTest.accepts V H t))).
Definition possible t := exists_block 4
 (supports (Var 3) (Var 2) (Var 1) (Var 0) (up 4 t)).
Lemma accepts_sub V H t f : subst_formula f (FreshTest.accepts V H t)=
 FreshTest.accepts (subst_term f V) (subst_term f H) (subst_term f t).
Proof.
 change (subst_formula f (ArgumentSelection.found V H selected world t probe)=FreshTest.accepts (subst_term f V) (subst_term f H) (subst_term f t)).
 rewrite ArgumentSelection.found_subst; reflexivity.
Qed.
Lemma accepts_ren V H t f : rename_formula f (FreshTest.accepts V H t)=
 FreshTest.accepts (rename_term f V) (rename_term f H) (rename_term f t).
Proof.
 change (rename_formula f (ArgumentSelection.found V H selected world t probe)=FreshTest.accepts (rename_term f V) (rename_term f H) (rename_term f t)).
 rewrite ArgumentSelection.found_rename; reflexivity.
Qed.
Lemma supports_sub W R V H t f : subst_formula f (supports W R V H t)=
 supports (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f H) (subst_term f t).
Proof.
 unfold supports; cbn [subst_formula]; rewrite ArithmeticHornModelSubstitution.original_model_subst,
 fact_subst,accepts_sub; unfold ObservationProgram.model; rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst; reflexivity.
Qed.
Lemma supports_ren W R V H t f : rename_formula f (supports W R V H t)=
 supports (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f H) (rename_term f t).
Proof.
 unfold supports; cbn [rename_formula]; rewrite ArithmeticCheckerFacts.model_rename,
 fact_rename,ArgumentSelection.model_rename,accepts_ren;reflexivity.
Qed.
Lemma possible_ren t f : rename_formula f (possible t)=possible (rename_term f t).
Proof.
 unfold possible; cbn [exists_block rename_formula]; rewrite supports_ren.
 unfold up; rewrite !ArithmeticEquality.rename_term_comp; reflexivity.
Qed.
Lemma sort_ren i f : rename_term f (sort_input i)=sort_input (rename_term f i).
Proof.
 unfold sort_input,SortObservation.tuple; cbn [apply_fields]; repeat first
 [rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename]; reflexivity.
Qed.
Lemma enter k : forall G A s, derives G (subst_formula s A) ->
 derives G (subst_formula (tail k s) (exists_block k A)).
Proof.
 induction k; intros G A s D; [exact D|].
 cbn [exists_block subst_formula]; apply (ex_intro _ _ (s k)).
 rewrite body_inst,tail_cons; exact (IHk G A s D).
Defined.
Lemma witness G W R V H t (D:derives G (supports W R V H t)) : derives G (possible t).
Proof.
 pose (v:=fun i=>nth i [H;V;R;W] Zero).
 unfold possible. rewrite <- (tail_formula 4 v (exists_block 4 _)).
 apply enter. rewrite supports_sub,assign_up;exact D.
Defined.
Theorem variable G : derives G (Not (possible var0)).
Proof.
 apply imp_intro; eapply (eliminate_block 4); [|apply here].
 match goal with |- derives (?A :: ?C) _ => pose proof (here C A) as D end.
 pose proof (and_left _ _ _ D) as R; pose proof (and_right _ _ _ D) as rest.
 pose proof (and_left _ _ _ rest) as N; pose proof (and_right _ _ _ rest) as obs.
 exact (imp_elim _ _ _ (FreshTest.rejects _ _ _ _ _ R (and_left _ _ _ obs) N) (and_right _ _ _ obs)).
Qed.
Lemma from_table G i R (raw : derives G (ArithmeticCheckerFacts.model index_table R (Succ index_table)))
 (T : derives G (FreshTable.test i R)) : derives G (possible (sort_input i)).
Proof.
 eapply ex_elim;[exact T|].
 unfold shift_formula;rewrite possible_ren,sort_ren.
 match goal with |- derives (?A::?C) _ => pose proof (and_right _ _ _ (here C A)) as rows end.
 pose proof (renaming _ _ S raw) as src;rewrite ArithmeticCheckerFacts.model_rename in src.
 apply (witness _ index_table (shift_term R) (shift_term (needed i)) (Var 0)).
 apply and_intro; [apply under;exact src|]. apply and_intro.
 - eapply ArithmeticNumericConstructors.zero; [apply under; exact src|apply ArithmeticOrderDeductions.reflexive].
 - apply and_intro; [exact (and_left _ _ _ rows)|exact (and_left _ _ _ (and_right _ _ _ rows))].
Qed.
Theorem universe G i : derives G (possible (sort_input i)).
Proof.
 eapply ex_elim;[exact (FreshTable.construct G i)|].
 unfold shift_formula;rewrite possible_ren,sort_ren.
 match goal with |- derives (?A::?C) _ => pose proof (and_right _ _ _ (here C A)) as rows end.
 exact (from_table _ _ _ (and_left _ _ _ rows) (and_right _ _ _ rows)).
Qed.
Theorem separate : derives [] (All (And (possible (sort_input (Var 0))) (Not (possible var0)))).
Proof. apply all_intro,and_intro; [apply universe|apply variable]. Qed.
Print Assumptions separate.
