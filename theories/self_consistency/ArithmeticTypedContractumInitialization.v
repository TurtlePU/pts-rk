(** Given the original substitution of the two typed normal children, EA
    chooses every auxiliary observer and constructs a rank certificate at
    the domain cap. The four stored numerical witnesses have one bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticEquality ArithmeticOriginalModelExistence ArithmeticFiniteSetActions ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticSelectedStampSupply ArithmeticTypedContractumScope ArithmeticTypedContractumStamps ArithmeticContractumStampStore
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampWitness ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram.
Module ArithmeticTypedContractumInitialization.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedContractumStamps.ArithmeticTypedContractumStamps ArithmeticContractumStampStore.ArithmeticContractumStampStore
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation reg:=ArithmeticTypedContractumScope.target.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Theorem in_scope G P s W R (M:derives G (conditions P)) (D:derives G (window P s)) (SC:derives G (scope W R s)):derives G (available P W R s).
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G P);[exact M|];intros J f S1 F Z V H m;cbv zeta;intros rd sf sp tbl;rewrite available_ren.
 eapply (from_typing _ (ArithmeticSelectedStampWitness.Settings (rename_parameters f P) F Z V H) S1);
 [exact rd|exact sf|exact sp|pose proof (m _ D) as d;rewrite window_ren in d;exact d|pose proof (m _ SC) as sc;rewrite scope_ren in sc;exact sc].
Qed.
Theorem at_target G P s R (M:derives G (conditions P)) (D:derives G (window P s))
 (MR:derives G (raw (reg P (s 12)) R (Succ (reg P (s 12))))):derives G (available P (reg P (s 12)) R s).
Proof. eapply in_scope;[exact M|exact D|apply and_intro;[exact MR|]].
 eapply (ArithmeticTypedContractumScope.scoped G P (s 12) (s 13) R (s 0) (s 5) (s 6) (s 10));[exact M|get D|exact MR|get D|get D|get D].
Qed.
Definition certified B W k n t g:=BEx (cap (Succ W))
 (And (raw (shift_term W) (Var 0) (Succ (shift_term W))) (stored (shift_term B) (shift_term W) (Var 0) (shift_term k) (shift_term n) (shift_term t) (shift_term g))).
Definition conclusion P (s:fs):=let W:=reg P (s 12) in certified (ceiling (carrier P) W (s 11)) W (s 11) (s 0) (s 10) (s 9).
Lemma stored_sub B W R k n t g f:subst_formula f (stored B W R k n t g)=stored (subst_term f B) (subst_term f W) (subst_term f R) (subst_term f k) (subst_term f n) (subst_term f t) (subst_term f g).
Proof. unfold stored;rewrite ArithmeticGroundHornSyntax.block_subst,row_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma certified_ren B W k n t g f:rename_formula f (certified B W k n t g)=certified (rn f B) (rn f W) (rn f k) (rn f n) (rn f t) (rn f g).
Proof. unfold certified,BEx;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,stored_ren;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Lemma conclusion_ren P s f:rename_formula f (conclusion P s)=conclusion (rename_parameters f P) (ren f s).
Proof. unfold conclusion;rewrite certified_ren,ceiling_ren,ArithmeticTypedContractumScope.target_ren;reflexivity. Qed.
Definition close G P (s:fs) R (H:derives G (Le R (cap (Succ (reg P (s 12)))))) (M:derives G (raw (reg P (s 12)) R (Succ (reg P (s 12)))))
 (Y:derives G (available P (reg P (s 12)) R s)):derives G (conclusion P s).
Proof. eapply (ex_intro _ _ R);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite ArithmeticHornModelSubstitution.original_model_subst,stored_sub,!ArithmeticEquality.instantiate_shift_term.
 cbn [subst_term replace_zero];rewrite ?ArithmeticEquality.instantiate_shift_term;apply and_intro;[exact H|apply and_intro;[exact M|exact Y]]. Defined.
Theorem construct G P s (M:derives G (conditions P)) (D:derives G (window P s)):derives G (conclusion P s).
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (reg P (s 12)) (Succ (reg P (s 12))))|].
 match goal with |-derives (?C::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G C);pose proof (and_right _ _ _ (here J C)) as h;pose proof (and_left _ _ _ (here J C)) as bz end.
 unfold shift_formula;rewrite conclusion_ren;unfold shift_term in h;rewrite ArithmeticTypedContractumScope.target_ren in h.
 match type of bz with derives ?J _=>change (derives J (Le (Var 0) (cap (Succ (rn S (reg P (s 12))))))) in bz end;rewrite ArithmeticTypedContractumScope.target_ren in bz.
 eapply (close _ (rename_parameters S P) (ren S s) (Var 0));[exact bz|exact h|].
 eapply at_target;[pose proof (m _ M) as mm;rewrite conditions_rename in mm;exact mm|pose proof (m _ D) as d;rewrite window_ren in d;exact d|exact h].
Qed.
End ArithmeticTypedContractumInitialization.
Print Assumptions ArithmeticTypedContractumInitialization.in_scope.
Print Assumptions ArithmeticTypedContractumInitialization.construct.
