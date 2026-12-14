(** The four receiver tables, the three physical cuts, and the shared
    certificate key for the contractum judgment and its rewrite trace. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticTermTowerBounds ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition cuts W R (a : env) :=
 let cut u b s := fact R (Succ W) Substitute [Zero;u;b;s] in
 And (cut (a 11) (a 6) (a 13)) (And (cut (a 12) (a 7) (a 14)) (cut (a 11) (a 8) (a 15))).
Definition bank mid a R H K S :=
 let W := Room.raw mid in let V := Room.six mid in
 And (model W R (Succ W)) (And (TypingProgram.model V R (Succ W) H)
 (And (CertificateLabels.model (Room.marks mid) K) (And (Rewrite.table V S) (cuts W R a)))).
Definition output mid (a : env) H K S q :=
 let V := Room.six mid in
 And (CertificateLabels.paired (Room.marks mid) K V H (a 0) (a 1) (a 2) q (a 13) (a 14) (a 15) (a 9))
 (Rewrite.row V S (it 1088 mid) (a 10) (a 5) q).
Definition contents mid a R H K S q :=
 And (bank mid a R H K S) (And (Le q (Room.six mid)) (output mid a H K S q)).

Lemma bank_sub mid a R H K T f : subst_formula f (bank mid a R H K T) =
 bank (subst_term f mid) (mapped (subst_term f) a) (subst_term f R) (subst_term f H) (subst_term f K) (subst_term f T).
Proof.
 unfold bank, cuts, TypingProgram.model, CertificateLabels.model; cbn [subst_formula].
 rewrite ArithmeticHornModelSubstitution.original_model_subst, !ArithmeticLeastModelSubstitution.least_subst,
   !ArithmeticHornModelSubstitution.relative_operator_subst, Rewrite.table_sub, !fact_subst.
 unfold Room.raw, Room.six, Room.marks; cbn [map subst_term]; rewrite !ArithmeticTermTowerBounds.iterate_subst; reflexivity.
Qed.
Lemma bank_ren mid a R H K T f : rename_formula f (bank mid a R H K T) =
 bank (rename_term f mid) (mapped (rename_term f) a) (rename_term f R) (rename_term f H) (rename_term f K) (rename_term f T).
Proof.
 rewrite <-ArithmeticDomainSyntax.variables_substitution, bank_sub, !ArithmeticSubstitutionComposition.term_variables.
 unfold bank, cuts, mapped; rewrite !ArithmeticSubstitutionComposition.term_variables; reflexivity.
Qed.
Lemma output_sub mid a H K T q f : subst_formula f (output mid a H K T q) =
 output (subst_term f mid) (mapped (subst_term f) a) (subst_term f H) (subst_term f K) (subst_term f T) (subst_term f q).
Proof.
 unfold output, CertificateLabels.paired, CertificateLabels.row, GradeInduction.typed, Rewrite.row;
 cbn [subst_formula]; rewrite !fact_subst.
 unfold Room.six, Room.marks; cbn [map subst_term]; rewrite !ArithmeticTermTowerBounds.iterate_subst; reflexivity.
Qed.
Lemma contents_sub mid a R H K T q f : subst_formula f (contents mid a R H K T q) =
 contents (subst_term f mid) (mapped (subst_term f) a) (subst_term f R) (subst_term f H) (subst_term f K)
 (subst_term f T) (subst_term f q).
Proof. unfold contents; cbn [subst_formula]; rewrite bank_sub, output_sub;
 unfold Room.six; rewrite ArithmeticTermTowerBounds.iterate_subst; reflexivity. Qed.
Lemma bounded_contents mid a R H K T q : bounded (contents mid a R H K T q).
Proof.
 unfold contents, bank, cuts, output, CertificateLabels.paired.
 apply bounded_and.
 - apply bounded_and; [apply ArithmeticHornModelSubstitution.original_model_bounded|].
   do 3 (apply bounded_and; [apply ArithmeticLeastModelSubstitution.least_bounded,
     ArithmeticRelativeHornSyntax.operator_bounded|]).
   apply bounded_and; [apply fact_bounded|apply bounded_and; apply fact_bounded].
 - apply bounded_and; [apply bounded_le|].
   apply bounded_and; [apply bounded_and; apply fact_bounded|apply fact_bounded].
Qed.
