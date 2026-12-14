(** Bounded existential interface for constructed identity replacement.
    Both output facts belong to the same actual hereditary worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticFiniteSetActions ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHornModelSubstitution.
Module ArithmeticIdentityReplacementPackage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution.
Definition entry W U r n t E:=And
  (fact U (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;E])
  (fact U (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;t;t]).
Definition certificate B W U r n t:=BEx B
  (entry (shift_term W) (shift_term U) (shift_term r) (shift_term n) (shift_term t) (Var 0)).
Definition point B W R U r n t:=And (ArithmeticHereditaryFacts.model W R (Succ B) U (Succ W)) (certificate B W U r n t).
Definition package B W R r n t:=BEx (capacity (Succ W))
  (point (shift_term B) (shift_term W) (shift_term R) (Var 0) (shift_term r) (shift_term n) (shift_term t)).
Lemma entry_bounded W U r n t E : bounded (entry W U r n t E).
Proof. apply bounded_and;apply fact_bounded. Qed.
Lemma certificate_bounded B W U r n t : bounded (certificate B W U r n t).
Proof. apply bounded_ex,entry_bounded. Qed.
Lemma point_bounded B W R U r n t : bounded (point B W R U r n t).
Proof. apply bounded_and;[apply hereditary_model_bounded|apply certificate_bounded]. Qed.
Lemma package_bounded B W R r n t : bounded (package B W R r n t).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma entry_rename W U r n t E f : rename_formula f (entry W U r n t E)=
  entry (rename_term f W) (rename_term f U) (rename_term f r) (rename_term f n) (rename_term f t) (rename_term f E).
Proof. unfold entry;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma entry_subst W U r n t E s : subst_formula s (entry W U r n t E)=
  entry (subst_term s W) (subst_term s U) (subst_term s r) (subst_term s n) (subst_term s t) (subst_term s E).
Proof. unfold entry;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma certificate_rename B W U r n t f : rename_formula f (certificate B W U r n t)=
  certificate (rename_term f B) (rename_term f W) (rename_term f U) (rename_term f r) (rename_term f n) (rename_term f t).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite entry_rename,!rename_shift;reflexivity. Qed.
Lemma certificate_subst B W U r n t s : subst_formula s (certificate B W U r n t)=
  certificate (subst_term s B) (subst_term s W) (subst_term s U) (subst_term s r) (subst_term s n) (subst_term s t).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite entry_subst,!lift_shift;reflexivity. Qed.
Lemma point_rename B W R U r n t f : rename_formula f (point B W R U r n t)=
  point (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f U) (rename_term f r) (rename_term f n) (rename_term f t).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.model_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst B W R U r n t s : subst_formula s (point B W R U r n t)=
  point (subst_term s B) (subst_term s W) (subst_term s R) (subst_term s U) (subst_term s r) (subst_term s n) (subst_term s t).
Proof. unfold point;cbn [subst_formula];rewrite hereditary_model_subst,certificate_subst;reflexivity. Qed.
Lemma package_rename B W R r n t f : rename_formula f (package B W R r n t)=
  package (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f r) (rename_term f n) (rename_term f t).
Proof. unfold package,BEx;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Definition introduce G B W U r n t E (BE:derives G (Le E B)) (HE:derives G (entry W U r n t E)) :
  derives G (certificate B W U r n t).
Proof.
  apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero];rewrite entry_subst;
    cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition package_intro G B W R U r n t (BU:derives G (Le U (capacity (Succ W))))
  (HP:derives G (point B W R U r n t)) : derives G (package B W R r n t).
Proof.
  apply (ex_intro _ _ U);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
    cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
End ArithmeticIdentityReplacementPackage.
Print Assumptions ArithmeticIdentityReplacementPackage.package_bounded.
