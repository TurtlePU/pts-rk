(** A source site consists of its syntax translation and the actual
    Church erasure at the decoded depth. The scope is retained for storing
    original contextual equations under a binder. *)
From Stdlib Require Import List.
From ManuscriptSourceCoherence Require Untagged UntaggedView UntaggedFunction.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunction ErasureFunctionViews TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticDomainSyntax ArithmeticHornModelSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation sh:=shift_term.
Definition tables e:=And(Untagged.table(e 0)(e 1))(And(model(e 2)(e 3)(Succ(e 2)))(TypingProgram.model(e 4)(e 3)(Succ(e 2))(e 5))).
Definition site e n x v a:=And(Untagged.row(e 0)(e 1)x v)(And(fact(e 5)(Succ(e 4)) Code[n;v;a])(fact(e 3)(Succ(e 2))Scope[n;a])).
Lemma tables_ren e f:rename_formula f(tables e)=tables(act f e).
Proof. unfold tables;cbn [rename_formula];rewrite UntaggedView.table_ren,model_rename,TypingViews.model_ren;reflexivity. Qed.
Lemma site_sub e n x v a s:subst_formula s(site e n x v a)=site(fun i=>st s(e i))(st s n)(st s x)(st s v)(st s a).
Proof. unfold site,Untagged.row;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma site_ren e n x v a f:rename_formula f(site e n x v a)=site(act f e)(rn f n)(rn f x)(rn f v)(rn f a).
Proof. unfold site,Untagged.row;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma site_bounded e n x v a:bounded(site e n x v a).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Theorem agree G e n m t u v a b (F:derives G(tables e))(L:derives G(site e n t u a))(R:derives G(site e m t v b)):
 derives G(Eq a b).
Proof.
 pose(H:=and_left _ _ _ F).
 pose(E:=UntaggedFunction.unique _ _ _ _ _ _ _ _ H H (and_left _ _ _ L)(and_left _ _ _ R)).
 pose(T:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ n)E (and_left _ _ _ (and_right _ _ _ L))).
 exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ F))(and_left _ _ _ (and_right _ _ _ F)) T
   (and_left _ _ _ (and_right _ _ _ R))).
Qed.
Definition signed V H n p a b:=fact H(Succ V)Tree[n;p;a;b].
Definition answer V H price n a b:=BEx price(signed(sh V)(sh H)(sh n)(Var 0)(sh a)(sh b)).
Lemma answer_sub V H z n a b s:subst_formula s(answer V H z n a b)=answer(st s V)(st s H)(st s z)(st s n)(st s a)(st s b).
Proof. unfold answer,signed,BEx;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma answer_ren V H z n a b f:rename_formula f(answer V H z n a b)=answer(rn f V)(rn f H)(rn f z)(rn f n)(rn f a)(rn f b).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,answer_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma put G V H z n a b p (bound:derives G(Le p z))(h:derives G(signed V H n p a b)):derives G(answer V H z n a b).
Proof. apply(ex_intro _ _ p);unfold inst,signed;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !instantiate_shift_term;apply and_intro;assumption. Qed.
Lemma take G V H z n a b Z (inrow:derives G(answer V H z n a b))
 (use:forall J f p,mv G J f->derives J(Le p(rn f z))->derives J(signed(rn f V)(rn f H)(rn f n)p(rn f a)(rn f b))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact inrow|];apply(use _ S (Var 0));[intros A h;apply under,renaming,h|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Print Assumptions agree.
