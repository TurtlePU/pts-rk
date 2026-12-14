(** Derive the source endpoint's normality from the original ReadN fact,
    eliminating the temporary normality model before offset transport. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedModelExistence ArithmeticRelativeModelCarrier ArithmeticReadbackNormality
 ArithmeticNormalCarrier ArithmeticStandardOffsetSetup ArithmeticStandardOffsetCarrier.
Module ArithmeticOffsetReadbackInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup.
Definition data P n t d u:=And
 (ArithmeticNormalizedFacts.fact (src_aux P) (Succ (src_bound P)) ReadN [n;t;d;u])
 (ArithmeticNormalizedFacts.fact (src_aux P) (Succ (src_bound P)) Normal [n;u]).
Lemma data_rename P n t d u f : rename_formula f (data P n t d u)=
 data (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold data;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition source_capacity G C B (HC:derives G (Le (ArithmeticNormalCarrier.limit C) B)) : derives G (Le C B).
Proof. eapply transitive;[eapply transitive;[exact (ArithmeticCallBounds.call_field G (slot Normal) [C;C] 0)|apply extend_right]|exact HC]. Defined.
Definition with_model G P C R T X n t d u (HM:derives G (conditions P))
 (MR:derives G (model C R (Succ C)))
 (MT:derives G (ArithmeticNormalizedFacts.model C R (Succ C) T (Succ C)))
 (MX:derives G (ArithmeticNormalizedFacts.model (ArithmeticNormalCarrier.limit C) R (Succ C) X
  (Succ (ArithmeticNormalCarrier.limit C))))
 (HC:derives G (Le (ArithmeticNormalCarrier.limit C) (src_bound P)))
 (HR:derives G (ArithmeticNormalizedFacts.fact T (Succ C) ReadN [n;t;d;u])) : derives G (data P n t d u).
Proof.
 pose proof (source_capacity G C (src_bound P) HC) as CB.
 pose proof (ArithmeticStandardOffsetCarrier.source_model G P HM) as MS.
 pose proof (ArithmeticStandardOffsetCarrier.source_auxiliary G P HM) as MN.
 apply and_intro.
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G C (src_bound P) C (src_bound P)
   R (src_original P) T (src_aux P) ReadN [n;t;d;u] CB CB MR MS MT MN HR).
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G (ArithmeticNormalCarrier.limit C) (src_bound P)
   C (src_bound P) R (src_original P) X (src_aux P) Normal [n;u] HC CB MR MS MX MN
   (ArithmeticReadbackNormality.readback_normal G true C (ArithmeticNormalCarrier.limit C) R (Succ C) T X n t d u
    MT MX (reflexive G _) HR)).
Defined.
Definition construct G P C R T n t d u (HM:derives G (conditions P))
 (MR:derives G (model C R (Succ C)))
 (MT:derives G (ArithmeticNormalizedFacts.model C R (Succ C) T (Succ C)))
 (HC:derives G (Le (ArithmeticNormalCarrier.limit C) (src_bound P)))
 (HR:derives G (ArithmeticNormalizedFacts.fact T (Succ C) ReadN [n;t;d;u])) : derives G (data P n t d u).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticNormalCarrier.limit_rename in PC.
 pose proof (renaming _ _ S HR) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (ArithmeticNormalCarrier.limit C) R (Succ C)
  (Succ (ArithmeticNormalCarrier.limit C))) as HExists.
 unfold BEx,shift_term in HExists;cbn [rename_term] in HExists;rewrite ?ArithmeticNormalCarrier.limit_rename in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite data_rename.
 eapply (with_model _ (rename_parameters S P) (shift_term C) (shift_term R) (shift_term T) (Var 0));
 [relax PM|relax PR|relax PT|eapply and_right;apply here|relax PC|relax PF].
Defined.
End ArithmeticOffsetReadbackInput.
Print Assumptions ArithmeticOffsetReadbackInput.construct.
