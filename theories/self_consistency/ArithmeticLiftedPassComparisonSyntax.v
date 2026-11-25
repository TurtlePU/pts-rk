(** Bounded comparison for two independently allocated lifted passes.
    Strong induction uses the original raw input; both output coordinates
    and the source decoration are quantified over the actual carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedPassComparisonSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Definition other (p:fs) i:=p(6+i).
Definition width (p:fs):=Add (p 0)((other p) 0).
Definition equal u a v b:=And (Eq u v)(Eq a b).
Definition point p t n l u a v b:=Imp (seen p n t l u a)(Imp (seen (other p) n t l v b)(equal u a v b)).
Definition row (p:fs) t:=alls 6 (width p)(point (ren (fun i=>6+i) p)(up 6 t)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property p:=row (ren S p)(Var 0).
Definition prior p t:=before (property p) t.
Lemma point_ext p q t n l u a v b (E:forall i,p i=q i):point p t n l u a v b=point q t n l u a v b.
Proof. unfold point,seen,other;repeat rewrite E;reflexivity. Qed.
Lemma point_ren p t n l u a v b f:rename_formula f (point p t n l u a v b)=point (ren f p)(rn f t)(rn f n)(rn f l)(rn f u)(rn f a)(rn f v)(rn f b).
Proof. unfold point,seen,equal;cbn [rename_formula];rewrite !ArithmeticLiftedPassProgram.fact_ren;reflexivity. Qed.
Lemma point_sub p t n l u a v b f:subst_formula f (point p t n l u a v b)=point (sub f p)(st f t)(st f n)(st f l)(st f u)(st f a)(st f v)(st f b).
Proof. unfold point,seen,equal;cbn [subst_formula];rewrite !ArithmeticLiftedPassProgram.fact_sub;reflexivity. Qed.
Lemma row_bounded p t:bounded (row p t).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;constructor]]. Qed.
Lemma row_ext p q t (E:forall i,p i=q i):row p t=row q t.
Proof. unfold row,width,other;rewrite (E 0),(E (6+0));f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma row_ren p t f:rename_formula f (row p t)=row (ren f p)(rn f t).
Proof. unfold row;rewrite all_block_rename,point_ren,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma row_sub p t f:subst_formula f (row p t)=row (sub f p)(st f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst p t:inst t (property p)=row p t.
Proof. unfold property,inst;rewrite row_sub;apply row_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren p f:rename_formula (lift_rename f)(property p)=property (ren f p).
Proof. unfold property;rewrite row_ren;apply row_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren p t f:rename_formula f (prior p t)=prior (ren f p)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition use G p n t l u a v b (I:derives G (row p t))(L:derives G (seen p n t l u a))(R:derives G (seen (other p) n t l v b)):derives G (equal u a v b).
Proof.
 assert (left:forall i,derives G (Le (nth i [n;t;l;u;a] Zero)(width p))) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 1)(Succ(p 0)) Shift [n;t;l;u;a] i L)|apply ArithmeticAdditionCancellation.extend_right]).
 assert (right:forall i,derives G (Le (nth i [n;t;l;v;b] Zero)(width p))) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (other p 1)(Succ(other p 0)) Shift [n;t;l;v;b] i R)|apply ArithmeticDigitBounds.extend_left]).
 pose (s:=fun i=>nth i [b;v;a;u;l;n] Zero);assert (w:forall i,i<6->derives G (Le (s i)(width p))) by (intros [|[|[|[|[|[|i]]]]]] h;try lia;first [exact (right 4)|exact (right 3)|exact (left 4)|exact (left 3)|exact (left 2)|exact (left 0)]).
 pose proof (assigned 6 G _ _ s w I) as z;rewrite point_sub,assign_up,(point_ext _ p _ _ _ _ _ _ _ (fun i=>assign_up 6 s (p i))) in z;exact (imp_elim _ _ _ (imp_elim _ _ _ z L) R).
Defined.
Definition child G p t n x l u a v b (I:derives G (prior p t))(D:derives G (Le (Succ x) t))(L:derives G (seen p n x l u a))(R:derives G (seen (other p) n x l v b)):derives G (equal u a v b).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t x I D) as r;rewrite property_inst in r;exact (use _ _ _ _ _ _ _ _ _ r L R). Defined.
End ArithmeticLiftedPassComparisonSyntax.
Print Assumptions ArithmeticLiftedPassComparisonSyntax.child.
