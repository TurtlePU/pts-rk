(** Bounded dependent sequences of ORIGINAL and arbitrary relative Horn
    least models. This factors the repeated table-existence scaffolding out
    of the worker model construction while retaining every actual certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticCheckerFacts
 ArithmeticOriginalModelExistence ArithmeticModelTelescope.
Module ArithmeticRelativeModelTelescope.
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
Inductive request:=
 | Original (bound:term)
 | Relative (program:list rule) (bound external external_domain:term).
Definition carrier q:=match q with Original B|Relative _ B _ _=>B end.
Definition storage q:=capacity (Succ (carrier q)).
Definition certificate q table:=match q with
 | Original B=>model B table (Succ B)
 | Relative P B R m=>least (operator P (shift_term B) (shift_term R) (shift_term m)) table (Succ B) end.
Definition map_request f q:=match q with
 | Original B=>Original (f B)
 | Relative P B R m=>Relative P (f B) (f R) (f m) end.
Lemma storage_rename q f : rename_term f (storage q)=storage (map_request (rename_term f) q).
Proof. destruct q;reflexivity. Qed.
Lemma storage_subst q f : subst_term f (storage q)=storage (map_request (subst_term f) q).
Proof. destruct q;reflexivity. Qed.
Lemma map_request_compose q f g : map_request f (map_request g q)=map_request (fun t=>f (g t)) q.
Proof. destruct q;reflexivity. Qed.
Lemma certificate_rename q t f : rename_formula f (certificate q t)=certificate (map_request (rename_term f) q) (rename_term f t).
Proof. destruct q;cbn [certificate map_request];[apply model_rename|rewrite least_rename,operator_rename;reflexivity]. Qed.
Lemma certificate_subst q t f : subst_formula f (certificate q t)=certificate (map_request (subst_term f) q) (subst_term f t).
Proof. destruct q;cbn [certificate map_request];[apply original_model_subst|rewrite least_subst,relative_operator_subst;reflexivity]. Qed.
Lemma certificate_bounded q t : bounded (certificate q t).
Proof. destruct q;cbn [certificate];[apply original_model_bounded|apply least_bounded,operator_bounded]. Qed.
Definition exists_model G q : derives G (BEx (storage q) (certificate (map_request shift_term q) (Var 0))).
Proof.
 destruct q as [B|P B R m].
 - exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B)).
 - pose proof (construct_least G (operator P (shift_term B) (shift_term R) (shift_term m)) (Succ B)
     (operator_bounded _ _ _ _)) as H.
   unfold ArithmeticPositiveActions.ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
Fixpoint telescope qs:=match qs with
| []=>Eq Zero Zero
| q::qs=>BEx (storage q) (And (certificate (map_request shift_term q) (Var 0)) (telescope qs)) end.
Lemma telescope_bounded qs : bounded (telescope qs).
Proof. induction qs;cbn [telescope];[constructor|apply bounded_ex,bounded_and;[apply certificate_bounded|exact IHqs]]. Qed.
Definition construct qs : forall G,derives G (telescope qs).
Proof. induction qs;intro G;cbn [telescope];[apply eq_reflexivity|apply ArithmeticModelTelescope.with_tail;[apply exists_model|apply IHqs]]. Defined.
Definition frame q tail:=And (Le (Var 0) (shift_term (storage q)))
 (And (certificate (map_request shift_term q) (Var 0)) (telescope tail)).
Fixpoint context qs G:=match qs with []=>G|q::tail=>context tail (frame q tail::map shift_formula G) end.
Definition push qs : forall G A,derives G A->derives (context qs G) (raise (length qs) A).
Proof.
 induction qs as [|q qs IH];intros G A H;cbn [context length];[rewrite raise_zero;exact H|].
 rewrite <-raise_next;apply IH,under;exact (renaming _ _ Datatypes.S H).
Defined.
Fixpoint certificates qs:=match qs with
| []=>Eq Zero Zero
| q::tail=>And (raise (length tail) (And (Le (Var 0) (shift_term (storage q)))
 (certificate (map_request shift_term q) (Var 0)))) (certificates tail) end.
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

End ArithmeticRelativeModelTelescope.
Print Assumptions ArithmeticRelativeModelTelescope.exists_model.
Print Assumptions ArithmeticRelativeModelTelescope.construct.
Print Assumptions ArithmeticRelativeModelTelescope.use_certificates.
