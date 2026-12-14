(** Elementary identity construction retains the actual Identity, EnvScope
    and consecutive-variable facts in a single carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerFacts ArithmeticHereditaryProgram
  ArithmeticVariableListBounds ArithmeticVariableListSyntax.
Module ArithmeticElementaryIdentitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticVariableListBounds.ArithmeticVariableListBounds.
Definition entry N W T A k E:=And (ArithmeticVariableListSyntax.entry N W T A Zero k E)
  (fact T (Succ W) (slot Identity) [k;E]).
Definition certificate N W T A k:=BEx (Exp (exponent N k))
  (entry (shift_term N) (shift_term W) (shift_term T) (shift_term A) (shift_term k) (Var 0)).
Definition point N W T A k:=Imp (Le k N) (certificate N W T A k).
Definition property N W T A:=point (shift_term N) (shift_term W) (shift_term T) (shift_term A) (Var 0).
Lemma entry_bounded N W T A k E : bounded (entry N W T A k E).
Proof. apply bounded_and;[apply ArithmeticVariableListSyntax.entry_bounded|apply fact_bounded]. Qed.
Lemma entry_rename N W T A k E f : rename_formula f (entry N W T A k E)=
  entry (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f k) (rename_term f E).
Proof. unfold entry;cbn [rename_formula];rewrite ArithmeticVariableListSyntax.entry_rename,fact_rename;reflexivity. Qed.
Lemma entry_subst N W T A k E s : subst_formula s (entry N W T A k E)=
  entry (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s k) (subst_term s E).
Proof. unfold entry;cbn [subst_formula];rewrite ArithmeticVariableListSyntax.entry_subst,fact_subst;reflexivity. Qed.
Lemma certificate_bounded N W T A k : bounded (certificate N W T A k).
Proof. apply bounded_ex,entry_bounded. Qed.
Lemma certificate_rename N W T A k f : rename_formula f (certificate N W T A k)=
  certificate (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f k).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite entry_rename,?exponent_rename,!rename_shift;reflexivity. Qed.
Lemma certificate_subst N W T A k s : subst_formula s (certificate N W T A k)=
  certificate (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s k).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite entry_subst,?exponent_subst,!lift_shift;reflexivity. Qed.
Definition introduce G N W T A k E (HE:derives G (entry N W T A k E)) : derives G (certificate N W T A k).
Proof.
  apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero];rewrite entry_subst,?exponent_subst;
    cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.extend_right|eapply and_left;eapply and_left;exact HE]|exact HE].
Defined.
Lemma point_bounded N W T A k : bounded (point N W T A k).
Proof. apply bounded_imp;[constructor|apply certificate_bounded]. Qed.
Lemma point_rename N W T A k f : rename_formula f (point N W T A k)=
  point (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f k).
Proof. unfold point;cbn [rename_formula rename_term];rewrite certificate_rename;reflexivity. Qed.
Lemma point_subst N W T A k s : subst_formula s (point N W T A k)=
  point (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s k).
Proof. unfold point;cbn [subst_formula subst_term];rewrite certificate_subst;reflexivity. Qed.
Lemma property_inst N W T A k : inst k (property N W T A)=point N W T A k.
Proof. unfold property,inst;rewrite point_subst,!instantiate_shift_term;reflexivity. Qed.
End ArithmeticElementaryIdentitySyntax.
Print Assumptions ArithmeticElementaryIdentitySyntax.certificate_bounded.
Print Assumptions ArithmeticElementaryIdentitySyntax.introduce.
