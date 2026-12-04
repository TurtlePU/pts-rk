(** Three bounded table numbers at one width. The original, typing and
    label rows all refer to the displayed judgment and certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation bill V:=(ArithmeticFiniteSetActions.capacity(Succ V)).
Definition matrix (e:env):=And(RawViews.old(e 3)(e 0))
 (And(TypingProgram.model(e 3)(e 0)(Succ(e 3))(e 1))
 (And(CertificateLabels.model(e 3)(e 2))
 (CertificateLabels.paired(e 3)(e 2)(e 3)(e 1)(e 4)(e 5)(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)))).
Lemma matrix_sub e f:subst_formula f(matrix e)=matrix(mapped(subst_term f)e).
Proof.
 unfold matrix,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row,
   TypingProgram.model,CertificateLabels.model;cbn [subst_formula].
 rewrite Resources.old_sub,!ArithmeticLeastModelSubstitution.least_subst,
   !ArithmeticHornModelSubstitution.relative_operator_subst,!fact_subst;reflexivity.
Qed.
Definition result U n D E c s h A g:=locals 3 (bill U)(matrix Var)
 [U;n;D;E;c;s;h;A;g](fun _=>Zero).
Lemma bounded_result U n D E c s h A g:bounded(result U n D E c s h A g).
Proof.
 apply locals_bounded;unfold matrix,CertificateLabels.paired.
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 do 2 (apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|]).
 apply bounded_and;apply fact_bounded.
Qed.
Lemma result_ren U n D E c s h A g f:rename_formula f(result U n D E c s h A g)=
 result(rn f U)(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f A)(rn f g).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma put G U P T M n D E c s h A g
 (p:derives G(Le P(bill U)))(t:derives G(Le T(bill U)))(m:derives G(Le M(bill U)))
 (raw:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model U P(Succ U)T))
 (labels:derives G(CertificateLabels.model U M))(pair:derives G(CertificateLabels.paired U M U T n D E c s h A g)):
 derives G(result U n D E c s h A g).
Proof.
 apply(introduce G 3 _ _ _ _ (fields[P;T;M](fun _=>Zero))).
 - intros [|[|[|i]]] small;cbn [fields];try lia;assumption.
 - unfold call;rewrite matrix_sub;exact(and_intro _ _ _ raw(and_intro _ _ _ six(and_intro _ _ _ labels pair))).
Qed.
Theorem use G U n D E c s h A g Z (input:derives G(result U n D E c s h A g))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P T M,
 derives J(Le P(bill(rn f U)))->derives J(Le T(bill(rn f U)))->derives J(Le M(bill(rn f U)))->
 derives J(model(rn f U)P(Succ(rn f U)))->derives J(TypingProgram.model(rn f U)P(Succ(rn f U))T)->
 derives J(CertificateLabels.model(rn f U)M)->derives J(CertificateLabels.paired(rn f U)M(rn f U)T
 (rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f A)(rn f g))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply eliminate;[exact input|];intros J f moved a sizes stored.
 unfold call in stored;rewrite matrix_sub in stored.
 apply(go J f moved(a 0)(a 1)(a 2));first[exact(sizes 0 ltac:(lia))|exact(sizes 1 ltac:(lia))|
 exact(sizes 2 ltac:(lia))|exact(and_left _ _ _ stored)|exact(and_left _ _ _(and_right _ _ _ stored))|
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ stored)))|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ stored)))].
Qed.
(** Allocate the original checker first, then the two independent tables
    over that same original checker. *)
Theorem with_tables G U Z
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P T M,
 derives J(Le P(bill(rn f U)))->derives J(Le T(bill(rn f U)))->derives J(Le M(bill(rn f U)))->
 derives J(model(rn f U)P(Succ(rn f U)))->derives J(TypingProgram.model(rn f U)P(Succ(rn f U))T)->
 derives J(CertificateLabels.model(rn f U)M)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.raw G U Zero Zero);intros J f mv R paid raw.
 eapply(Supply.collect 2 J Supply.kinds(fun _=>rn f U)(rn f U)R);intros K g mv' a rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go K _ (Supply.join _ _ _ _ _ mv mv')(rn g R)(a 0)(a 1)).
 - pose proof(mv' _ paid)as b;change(derives K(Le(rn g R)(bill(rn g(rn f U)))))in b;rewrite rename_term_comp in b;exact b.
 - rewrite <-rename_term_comp;exact(fst(rows 0 ltac:(lia))).
 - rewrite <-rename_term_comp;exact(fst(rows 1 ltac:(lia))).
 - change(derives J(RawViews.old(rn f U)R))in raw;pose proof(mv' _ raw)as r;rewrite Allocation.old_ren,rename_term_comp in r;exact r.
 - rewrite <-rename_term_comp;exact(snd(rows 0 ltac:(lia))).
 - rewrite <-rename_term_comp;exact(snd(rows 1 ltac:(lia))).
Qed.
Print Assumptions with_tables.
Print Assumptions use.
