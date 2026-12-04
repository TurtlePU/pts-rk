(** An original equality acts on any two chosen zero-rank erasures.
    Its quantifier bound comes from the two erasure rows themselves. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptUntaggedEquality Require Export Sites.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition mapped (s:term->term)(e:nat->term)i:=s(e i).
Definition pair e n x y v a w b:=And(site e n x v a)(site e n y w b).
Definition branch e V H z n x y (p:nat->term):=Imp(pair e n x y(p 0)(p 1)(p 2)(p 3))(answer V H z n(p 1)(p 3)).
Definition family e V H z n x y:=alls 4(e 4)(branch(mapped(up 4)e)(up 4 V)(up 4 H)(up 4 z)(up 4 n)(up 4 x)(up 4 y)Var).
Lemma branch_sub e V H z n x y p s:subst_formula s(branch e V H z n x y p)=
 branch(mapped(st s)e)(st s V)(st s H)(st s z)(st s n)(st s x)(st s y)(mapped(st s)p).
Proof. unfold branch,pair;cbn [subst_formula];rewrite !site_sub,answer_sub;reflexivity. Qed.
Lemma branch_ren e V H z n x y p f:rename_formula f(branch e V H z n x y p)=
 branch(act f e)(rn f V)(rn f H)(rn f z)(rn f n)(rn f x)(rn f y)(act f p).
Proof. unfold branch,pair;cbn [rename_formula];rewrite !site_ren,answer_ren;reflexivity. Qed.
Lemma family_sub e V H z n x y s:subst_formula s(family e V H z n x y)=
 family(mapped(st s)e)(st s V)(st s H)(st s z)(st s n)(st s x)(st s y).
Proof. unfold family;rewrite ArithmeticUniversalBlocks.block_subst,branch_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold branch,pair,site,mapped;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma family_ren e V H z n x y f:rename_formula f(family e V H z n x y)=family(act f e)(rn f V)(rn f H)(rn f z)(rn f n)(rn f x)(rn f y).
Proof. unfold family;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,branch_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold branch,pair,site,mapped,act;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma small e V H z n x y:bounded(family e V H z n x y).
Proof. apply alls_bounded,bounded_imp;[apply bounded_and;apply site_bounded|apply bounded_ex,ArithmeticCheckerFacts.fact_bounded]. Qed.
Theorem specialize G e V H z n x y v a w b (D:derives G(family e V H z n x y))
 (L:derives G(site e n x v a))(R:derives G(site e n y w b)):derives G(answer V H z n a b).
Proof.
 pose(p:=fun i=>nth i[v;a;w;b]Zero).
 pose(l:=and_left _ _ _ (and_right _ _ _ L));pose(r:=and_left _ _ _ (and_right _ _ _ R)).
 pose proof(ArithmeticUniversalBlocks.assigned 4 G (e 4) _ p ltac:(intros [|[|[|[|i]]]] hi;first[
  exact(Payment.within _ _ _ _ _ 1 l)|exact(Payment.within _ _ _ _ _ 2 l)|
  exact(Payment.within _ _ _ _ _ 1 r)|exact(Payment.within _ _ _ _ _ 2 r)|lia]) D)as I.
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in I;unfold branch,pair,site,mapped in I;
 rewrite !ArithmeticLocalAssignments.assign_up in I;exact(imp_elim _ _ _ I(and_intro _ _ _ L R)).
Qed.
Theorem introduce G e V H z n x y
 (use:forall J f v a w b,mv G J f->derives J(site(act f e)(rn f n)(rn f x)v a)->
 derives J(site(act f e)(rn f n)(rn f y)w b)->derives J(answer(rn f V)(rn f H)(rn f z)(rn f n)a b)):
 derives G(family e V H z n x y).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply(use _ (fun i=>4+i)(Var 0)(Var 1)(Var 2)(Var 3));[apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Print Assumptions specialize.
Print Assumptions introduce.
