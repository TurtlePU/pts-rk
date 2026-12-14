(** Allocate the two auxiliary graphs once before induction. The original
    grade and scope observers occupy unchanged coordinates in the new tuple. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticFiniteSetActions ArithmeticCallSyntax ArithmeticStampCopyProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticContractumStampStore ArithmeticUniformSweepActions ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction.
Module ArithmeticLiftedPassSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLiftedPassStorage.ArithmeticLiftedPassStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation lm:=ArithmeticLiftedPassProgram.model.
Definition insert (p:fs) W R C Z (i:nat):=match i with 0|1|2|3|4|5|6|7|8|9|10=>p i|11=>W|12=>R|13=>C|14=>Z|_=>p (i-4) end.
Definition restore (p:fs) (i:nat):=match i with 0|1|2|3|4|5|6|7|8|9|10=>p i|_=>p (4+i) end.
Lemma restore_slot p W R C Z i:restore (insert p W R C Z) i=p i.
Proof. do 11 (destruct i as [|i];[reflexivity|]);reflexivity. Qed.
Lemma price_sub B W d l f:st f (ArithmeticContractumStampStore.price B W d l)=ArithmeticContractumStampStore.price (st f B) (st f W) (st f d) (st f l).
Proof. reflexivity. Qed.
Lemma bound_sub p U f:st f (bound p U)=bound (sub f p) (st f U).
Proof. unfold bound,cost,ArithmeticStampCopyProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite price_sub,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma size_sub p U f:st f (size p U)=size (sub f p) (st f U).
Proof. unfold size,ArithmeticLiftedPassProgram.query;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst,bound_sub;cbn [map];rewrite ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma ready_sub p q f:subst_formula f (ready p q)=ready (sub f p) (sub f q).
Proof. unfold ready,ArithmeticLiftedPassConstructors.tables,fields;cbn [subst_formula];rewrite ArithmeticStampCopyProgram.model_subst,ArithmeticLiftedPassProgram.model_sub;cbn [subst_term];rewrite bound_sub,size_sub;reflexivity. Qed.
Definition choose_copy G p q X (go:forall K f C,ext G K f->derives K (cm (bound (ren f p) (rn f(q 2))) (rn f(q 1)) (Succ(rn f(q 2))) C)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticStampCopyProgram.exists_model G (bound p (q 2)) (q 1) (Succ(q 2)))|]. eapply (go _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G _));unfold shift_term;rewrite <-bound_ren;eapply and_right;apply here. Defined.
Definition choose_pass G p q C X (go:forall K f Z,ext G K f->derives K (lm (size (ren f p) (rn f(q 2))) (rn f(q 1)) (Succ(rn f(q 2))) (rn f C) (Succ(bound (ren f p) (rn f(q 2)))) Z)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticLiftedPassProgram.exists_model G (size p (q 2)) (q 1) (Succ(q 2)) C (Succ(bound p (q 2))))|]. eapply (go _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G _));unfold shift_term;rewrite <-size_ren,<-bound_ren;eapply and_right;apply here. Defined.
Theorem allocate G (p q:fs) X (go:forall K f C Z,ext G K f->derives K (ready (insert (ren f p) (rn f (q 2)) (rn f (q 1)) C Z) (ren f q))->derives K (rename_formula f X)):derives G X.
Proof. eapply (choose_copy G p q);intros J f C m cp;eapply (choose_pass J (ren f p) (ren f q) C);intros K g Z v pg;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go K (fun i=>g(f i)) (rn g C) Z (ArithmeticRankedOccurrenceInduction.compose G J K f g m v));apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|apply and_intro]].
 - pose proof (v _ cp) as cc;rewrite ArithmeticStampCopyProgram.model_rename,bound_ren in cc;cbn [rename_term] in cc;unfold bound,rank,ren in cc|-*;repeat rewrite ArithmeticEquality.rename_term_comp in cc;exact cc.
 - unfold ArithmeticLiftedPassConstructors.tables,fields,insert,size,bound,rank,ren in pg|-*;cbn beta in pg|-*;repeat rewrite ArithmeticEquality.rename_term_comp in pg;exact pg.
Qed.
End ArithmeticLiftedPassSupply.
Print Assumptions ArithmeticLiftedPassSupply.allocate.
