(** Bounded dependent sequences of arbitrary positive least models.
    Original, relative Horn and direct-offset context models use the same
    finite closure construction, with all actual certificates retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticCheckerFacts
 ArithmeticOriginalModelExistence ArithmeticModelTelescope.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveSyntax ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticCheckerRules ArithmeticOffsetContextParameters ArithmeticOffsetContextSyntax.
Module ArithmeticPositiveModelTelescope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
 ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
 ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Record request:=Request {
 carrier:term;
 body:ArithmeticPositiveSyntax.expression;
 body_bounded:ArithmeticPositiveSyntax.bounded_expression body
}.
Definition storage q:=capacity (Succ (carrier q)).
Definition certificate q table:=least (body q) table (Succ (carrier q)).
Definition rename_request f q:=Request (rename_term f (carrier q))
 (ArithmeticPositiveSyntax.rename (lift_rename f) (body q))
 (ArithmeticPositiveSyntax.rename_bounded_expression _ (body_bounded q) _).
Lemma storage_rename q f : rename_term f (storage q)=storage (rename_request f q).
Proof. reflexivity. Qed.
Lemma certificate_rename q t f : rename_formula f (certificate q t)=certificate (rename_request f q) (rename_term f t).
Proof. unfold certificate;rewrite least_rename;reflexivity. Qed.
Lemma certificate_bounded q t : bounded (certificate q t).
Proof. apply least_bounded,body_bounded. Qed.
Definition original B:=Request B
 (ArithmeticBoundedHornOperator.operator ArithmeticCheckerRules.program (shift_term B))
 (ArithmeticBoundedHornOperator.operator_bounded _ _).
Definition relative P B R m:=Request B
 (ArithmeticRelativeHornSyntax.operator P (shift_term B) (shift_term R) (shift_term m))
 (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _).
Definition offset_context P:=Request (ArithmeticOffsetContextParameters.context_bound P)
 (ArithmeticOffsetContextSyntax.operator (ArithmeticOffsetContextParameters.rename_parameters Datatypes.S P))
 (ArithmeticOffsetContextSyntax.operator_bounded _).
Lemma original_certificate B t f : certificate (rename_request f (original B)) t=
 ArithmeticCheckerFacts.model (rename_term f B) t (Succ (rename_term f B)).
Proof. unfold certificate,rename_request,original;cbn [body carrier];rewrite ArithmeticHornOperatorActions.operator_rename;reflexivity. Qed.
Definition relative_model P B R m t n:=least
 (ArithmeticRelativeHornSyntax.operator P (shift_term B) (shift_term R) (shift_term m)) t n.
Lemma relative_model_rename P B R m t n f : rename_formula f (relative_model P B R m t n)=
 relative_model P (rename_term f B) (rename_term f R) (rename_term f m) (rename_term f t) (rename_term f n).
Proof. unfold relative_model;rewrite least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma relative_certificate P B R m t f : certificate (rename_request f (relative P B R m)) t=
 relative_model P (rename_term f B) (rename_term f R) (rename_term f m) t (Succ (rename_term f B)).
Proof. unfold certificate,rename_request,relative;cbn [body carrier];rewrite ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma context_certificate P t f : certificate (rename_request f (offset_context P)) t=
 ArithmeticOffsetContextSyntax.model (ArithmeticOffsetContextParameters.rename_parameters f P) t
 (Succ (rename_term f (ArithmeticOffsetContextParameters.context_bound P))).
Proof. unfold certificate,rename_request,offset_context;cbn [body carrier];rewrite ArithmeticOffsetContextSyntax.operator_rename;reflexivity. Qed.
Definition exists_model G q : derives G (BEx (storage q) (certificate (rename_request Datatypes.S q) (Var 0))).
Proof. exact (construct_least G (body q) (Succ (carrier q)) (body_bounded q)). Defined.
Fixpoint telescope qs:=match qs with
| []=>Eq Zero Zero
| q::qs=>BEx (storage q) (And (certificate (rename_request Datatypes.S q) (Var 0)) (telescope qs)) end.
Lemma telescope_bounded qs : bounded (telescope qs).
Proof. induction qs;cbn [telescope];[constructor|apply bounded_ex,bounded_and;[apply certificate_bounded|exact IHqs]]. Qed.
Definition construct qs : forall G,derives G (telescope qs).
Proof. induction qs;intro G;cbn [telescope];[apply eq_reflexivity|apply ArithmeticModelTelescope.with_tail;[apply exists_model|apply IHqs]]. Defined.
Definition frame q tail:=And (Le (Var 0) (shift_term (storage q)))
 (And (certificate (rename_request Datatypes.S q) (Var 0)) (telescope tail)).
Fixpoint context qs G:=match qs with []=>G|q::tail=>context tail (frame q tail::map shift_formula G) end.
Definition push qs : forall G A,derives G A->derives (context qs G) (raise (length qs) A).
Proof.
 induction qs as [|q qs IH];intros G A H;cbn [context length];[rewrite raise_zero;exact H|].
 rewrite <-raise_next;apply IH,under;exact (renaming _ _ Datatypes.S H).
Defined.
Fixpoint certificates qs:=match qs with
| []=>Eq Zero Zero
| q::tail=>And (raise (length tail) (And (Le (Var 0) (shift_term (storage q)))
 (certificate (rename_request Datatypes.S q) (Var 0)))) (certificates tail) end.
Lemma certificates_bounded qs : bounded (certificates qs).
Proof. induction qs;cbn [certificates];[constructor|apply bounded_and;[apply rename_bounded,bounded_and;[constructor|apply certificate_bounded]|exact IHqs]]. Qed.
Definition certify qs : forall G,derives (context qs G) (certificates qs).
Proof.
 induction qs as [|q qs IH];intro G;cbn [context certificates];[apply eq_reflexivity|].
 apply and_intro;[apply push, and_intro;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here]|apply IH].
Defined.
Definition eliminate qs : forall G A,derives (context qs G) (raise (length qs) A)->derives G (telescope qs)->derives G A.
Proof.
 induction qs as [|q qs IH];intros G A H HT;cbn [context length telescope] in *.
 - rewrite raise_zero in H;exact H.
 - eapply ex_elim;[exact HT|].
   eapply IH;[|eapply and_right;eapply and_right;apply here].
   rewrite raise_next;exact H.
Defined.
Definition use_certificates G qs A
 (H:derives (certificates qs::context qs G) (raise (length qs) A)) : derives G A.
Proof. eapply eliminate;[|apply construct].
 exact (imp_elim _ _ _ (imp_intro _ _ _ H) (certify qs G)). Defined.

End ArithmeticPositiveModelTelescope.
Print Assumptions ArithmeticPositiveModelTelescope.exists_model.
Print Assumptions ArithmeticPositiveModelTelescope.construct.
Print Assumptions ArithmeticPositiveModelTelescope.use_certificates.
