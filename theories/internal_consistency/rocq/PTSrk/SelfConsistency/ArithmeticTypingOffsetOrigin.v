(** Reuse fixed origin typing through successive binders. The actual
    one-step shifts extend direct offsets; no current output typing or
    new typing-model existence is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetShiftExtension
 ArithmeticOffsetContextData ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetResults ArithmeticTypingOffset.
Module ArithmeticTypingOffsetOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Definition offset P k d t u:=ArithmeticOffsetSubstitutionSyntax.offset (substitutions P) k d t u.
Definition shifted P k t u:=fact (ArithmeticOffsetSubstitutionSetup.raw_source_table (substitutions P))
 (Succ (ArithmeticOffsetSubstitutionSetup.raw_source_bound (substitutions P))) Shift [k;t;u].
Definition origin P n D t A:=fact (src_aux P) (Succ (src_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;t;A].
Definition type_scope P n A:=fact (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
 (Succ (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))) Scope [n;A].
Lemma offset_rename P k d t u f : rename_formula f (offset P k d t u)=
 offset (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f t) (rename_term f u).
Proof. unfold offset;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Lemma offset_subst P k d t u f : subst_formula f (offset P k d t u)=
 offset (subst_parameters f P) (subst_term f k) (subst_term f d) (subst_term f t) (subst_term f u).
Proof. unfold offset;rewrite ArithmeticOffsetSubstitutionSyntax.offset_subst;reflexivity. Qed.
Lemma shifted_rename P k t u f : rename_formula f (shifted P k t u)=
 shifted (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f u).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma origin_rename P n D t A f : rename_formula f (origin P n D t A)=
 origin (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof. unfold origin;rewrite fact_rename;reflexivity. Qed.
Lemma type_scope_rename P n A f : rename_formula f (type_scope P n A)=
 type_scope (rename_parameters f P) (rename_term f n) (rename_term f A).
Proof. unfold type_scope;rewrite fact_rename;reflexivity. Qed.
Definition advance G P n k d t u v (HM:derives G (conditions P))
 (HA:derives G (Eq (amount P) (Succ d))) (HK:derives G (Le k n))
 (HS:derives G (type_scope P n t)) (HU:derives G (offset P k d t u))
 (HV:derives G (shifted P k u v)) : derives G (offset P k (amount P) t v).
Proof.
 assert (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)))).
 { eapply left_equality;[exact HA|exact (amount_input_bound G P HM)]. }
 pose proof (ArithmeticOffsetShiftExtension.advance G (substitutions P) n k d t u v
  (substitution_conditions G P HM) HD HK HS HU HV) as H.
 eapply ArithmeticFactTransport.transport;[|exact H].
 split;[apply eq_reflexivity|split;[apply symmetry;exact HA|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition value P n E k t A u B:=And (offset P k (amount P) t u)
 (And (offset P k (amount P) A B) (ArithmeticTypingOffsetResults.result P n E u B)).
Lemma value_bounded P n E k t A u B : bounded (value P n E k t A u B).
Proof. unfold value,ArithmeticTypingOffsetResults.result;apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma value_rename P n E k t A u B f : rename_formula f (value P n E k t A u B)=
 value (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f k)
 (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f B).
Proof. unfold value;cbn [rename_formula];rewrite !offset_rename,ArithmeticTypingOffsetResults.result_rename;reflexivity. Qed.
Lemma value_subst P n E k t A u B f : subst_formula f (value P n E k t A u B)=
 value (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f k)
 (subst_term f t) (subst_term f A) (subst_term f u) (subst_term f B).
Proof. unfold value,ArithmeticTypingOffsetResults.result;cbn [subst_formula];rewrite !offset_subst,!fact_subst;reflexivity. Qed.
Definition value_depth G P n m E k t A u B (HE:derives G (Eq n m))
 (HV:derives G (value P n E k t A u B)) : derives G (value P m E k t A u B).
Proof. apply and_intro;[eapply and_left;exact HV|apply and_intro;[eapply and_left;eapply and_right;exact HV|]].
 eapply ArithmeticTypingOffsetResults.depth_equal;[exact HE|do 2 eapply and_right;exact HV]. Defined.
Definition preserve G P n D t A k d u B E v C (HM:derives G (conditions P))
 (HA:derives G (Eq (amount P) (Succ d))) (HK:derives G (Le k n))
 (HT:derives G (origin P n D t A)) (SA:derives G (type_scope P n A))
 (HU:derives G (offset P k d t u)) (HB:derives G (offset P k d A B))
 (HV:derives G (shifted P k u v)) (HC:derives G (shifted P k B C))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E)) :
 derives G (value P (Add n (amount P)) E k t A v C).
Proof.
 assert (ST:derives G (type_scope P n t)).
 { exact (scope_input_fact G P Scope [n;t] HM (ArithmeticTypingOffsetCarrier.typed_subject G P n D t A HM HT)). }
 pose proof (advance G P n k d t u v HM HA HK ST HU HV) as RV.
 pose proof (advance G P n k d A B C HM HA HK SA HB HC) as RC.
 apply and_intro;[exact RV|apply and_intro;[exact RC|]].
 exact (ArithmeticTypingOffset.typing_transport G P n D t A k E v C HM HT HI RV RC).
Defined.
End ArithmeticTypingOffsetOrigin.
Print Assumptions ArithmeticTypingOffsetOrigin.advance.
Print Assumptions ArithmeticTypingOffsetOrigin.preserve.
