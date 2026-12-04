(** Allocate the compact scope and substitution donors in EA. The structural
    trace also has a bounded table witness, independent of the two donors. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticOriginalModelExistence ArithmeticSourceStageSelection
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptSignedSubstitution Require Export Window.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Lemma original G w Z (go:forall J f,moves G J f->forall R,derives J(raw(rn f w)R)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G w(Succ w))|].
 match goal with |-derives (?A::?K) _=>exact(go _ S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_right _ _ _(here K A)))end. Qed.
Lemma donors G u c Z(go:forall J f,moves G J f->forall P S,derives J(raw(rn f u)P)->derives J(raw(rn f c)S)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(original G u);intros J f m P M;eapply(original J(rn f c));intros K g l T N.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose proof(l _ M)as M';unfold raw in M';rewrite model_rename in M';cbn[rename_term]in M'.
 rewrite ArithmeticEquality.rename_term_comp in N;rewrite ArithmeticEquality.rename_term_comp in M'.
 exact(go _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m l)_ _ M' N). Qed.
Lemma services G v X Z(go:forall J f,moves G J f->forall P S D,
 derives J(raw(compact(rn f v))P)->derives J(raw(calls(rn f v))S)->derives J(Rewrite.table(rn f X)D)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact(Rewrite.build G X)|].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(tr:=and_right _ _ _(here K A))end.
 unfold shift_formula;eapply(donors _ (compact(rn S v))(calls(rn S v)));intros J f l P T M N.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold compact,calls in M,N;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in M,N.
 pose proof(l _ tr)as t;rewrite Rewrite.table_ren in t;unfold shift_term in t;rewrite ArithmeticEquality.rename_term_comp in t.
 exact(go _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m l)_ _ _ M N t).
Qed.
Print Assumptions services.
