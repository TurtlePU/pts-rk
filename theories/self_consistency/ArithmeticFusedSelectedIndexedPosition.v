(** At binder depth b the argument has been lifted by b, while the
    substituted index has advanced from k to k+b. Both are witnessed at
    the same synchronized typed source and physical copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSelectedContext ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuerySource ArithmeticTypedOffsetPrefix ArithmeticOffsetShiftCoherenceSetup ArithmeticStampCopyProgram
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedPosition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation copy:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation state:=ArithmeticFusedSelectedContext.state. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded.
Definition anchor X P(w:fs)N E b c n x:=And(Eq c(Add(w 4)b))(state X P w N E b n x).
Definition position X P w N E b c n x t l u m:=And(anchor X P w N E b c n x)(And(sel(obs X)(selections X)N c t l(w 7))(copy(box w)c x(w 6)t l u m)).
Lemma anchor_ren X P w N E b c n x f:rename_formula f(anchor X P w N E b c n x)=anchor(ren f X)(rp f P)(rr f w)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x).
Proof. unfold anchor;cbn [rename_formula rename_term];rewrite ArithmeticFusedSelectedContext.state_ren;reflexivity. Qed.
Lemma position_ren X P w N E b c n x t l u m f:rename_formula f(position X P w N E b c n x t l u m)=
 position(ren f X)(rp f P)(rr f w)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f t)(rn f l)(rn f u)(rn f m).
Proof. unfold position,sel;cbn [rename_formula];rewrite anchor_ren,ArithmeticSelectedStampProgram.selected_rename,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Lemma position_sub X P w N E b c n x t l u m f:subst_formula f(position X P w N E b c n x t l u m)=
 position(sub f X)(sp f P)(ss f w)(st f N)(st f E)(st f b)(st f c)(st f n)(st f x)(st f t)(st f l)(st f u)(st f m).
Proof. unfold position,anchor,state,sel,copy,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;cbn [subst_formula subst_term].
 rewrite ArithmeticTypedOffsetPrefix.state_subst,ArithmeticOffsetShiftCoherenceSetup.renamed_subst,ArithmeticSelectedStampProgram.selected_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst;reflexivity. Qed.
Lemma position_bounded X P w N E b c n x t l u m:bounded(position X P w N E b c n x t l u m).
Proof. unfold position,anchor,copy;repeat first[apply ArithmeticFusedSelectedContext.state_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_eq]. Qed.
Definition start G X P w t T l u m(M:derives G(ArithmeticSelectedStampLeaves.ready X))(F:derives G(funded X P w))
 (typed:derives G(ArithmeticTypedEnvironmentSyntax.typing(obs X)(w 0)(w 1)t T))
 (selected:derives G(sel(obs X)(selections X)(w 0)(w 4)t l(w 7)))(move:derives G(copy(box w)(w 4)(w 5)(w 6)t l u m)):
 derives G(position X P w(w 0)(w 1)Zero(w 4)(w 3)(w 5)t l u m).
Proof. apply and_intro;[apply and_intro;[apply symmetry;apply arithmetic,addition_zero|eapply ArithmeticFusedSelectedContext.start;[exact M|eapply and_left;exact F|exact typed|do 2 eapply and_right;exact F]]|apply and_intro;assumption]. Qed.
End ArithmeticFusedSelectedIndexedPosition.
Print Assumptions ArithmeticFusedSelectedIndexedPosition.start.
