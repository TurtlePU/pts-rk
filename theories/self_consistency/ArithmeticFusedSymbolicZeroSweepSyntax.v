(** The bounded induction property for a zero-capped source decoration:
    every actual lifted sweep, at any observed depth, fixes both fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLiftedPassProgram
 ArithmeticLiftedPassConstructors ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicZeroSweepSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition grid (p:fs)(i:nat):=p (4+i).
Definition step (p:fs) n t l u a:=ArithmeticLiftedPassProgram.fact (p 5)(p 4) n t l u a.
Definition same t l u a:=And (Eq u t)(Eq a l).
Definition point p d t l n u a:=Imp (Eq d Zero)(Imp (step p n t l u a)(same t l u a)).
Definition row (p:fs) d t l:=alls 3 (p 4)(point (ren (fun j=>3+j) p)(up 3 d)(up 3 t)(up 3 l)(Var 2)(Var 1)(Var 0)).
Lemma point_ext p q d t l n u a (H:forall i,p i=q i):point p d t l n u a=point q d t l n u a.
Proof. unfold point,step;rewrite !H;reflexivity. Qed.
Lemma point_ren p d t l n u a f:rename_formula f (point p d t l n u a)=point (ren f p)(rn f d)(rn f t)(rn f l)(rn f n)(rn f u)(rn f a).
Proof. unfold point,step,same;cbn [rename_formula];rewrite ArithmeticLiftedPassProgram.fact_ren;reflexivity. Qed.
Lemma point_sub p d t l n u a f:subst_formula f (point p d t l n u a)=point (sub f p)(st f d)(st f t)(st f l)(st f n)(st f u)(st f a).
Proof. unfold point,step,same;cbn [subst_formula];rewrite ArithmeticLiftedPassProgram.fact_sub;reflexivity. Qed.
Lemma row_ext p q d t l (H:forall i,p i=q i):row p d t l=row q d t l.
Proof. unfold row;rewrite (H 4);f_equal;apply point_ext;intro i;unfold ren;rewrite H;reflexivity. Qed.
Lemma row_ren p d t l f:rename_formula f (row p d t l)=row (ren f p)(rn f d)(rn f t)(rn f l).
Proof. unfold row;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma row_sub p d t l f:subst_formula f (row p d t l)=row (sub f p)(st f d)(st f t)(st f l).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Definition motive:ArithmeticRankedOccurrenceInduction.motive.
Proof. refine (ArithmeticRankedOccurrenceInduction.Motive (fun p d _ t l _ _=>row p d t l) _ _ _ _).
 - intros;apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|unfold same;repeat constructor]].
 - intros;apply row_ext;assumption. - intros;apply row_ren. - intros;apply row_sub.
Defined.
Definition use G p d t l n u a (I:derives G (row p d t l))(Z:derives G (Eq d Zero))(E:derives G (step p n t l u a)):derives G (same t l u a).
Proof.
 pose (xs:=fun i=>nth i [a;u;n] Zero);assert (B:forall i,i<3->derives G (Le (xs i)(p 4))).
 { intros [|[|[|i]]] z;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G (p 5)(Succ(p 4)) ArithmeticCheckerProgram.Shift [n;t;l;u;a] 4 E)|exact (ArithmeticCheckerFacts.field_bound G (p 5)(Succ(p 4)) ArithmeticCheckerProgram.Shift [n;t;l;u;a] 3 E)|exact (ArithmeticCheckerFacts.field_bound G (p 5)(Succ(p 4)) ArithmeticCheckerProgram.Shift [n;t;l;u;a] 0 E)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G _ _ xs B I) as out;rewrite point_sub,!assign_up,(point_ext _ p _ _ _ _ _ _ (fun j=>assign_up 3 xs (p j))) in out;exact (imp_elim _ _ _ (imp_elim _ _ _ out Z) E).
Defined.
Definition build G p d t l (go:forall K f n u a,ext G K f->derives K (Eq (rn f d) Zero)->derives K (step (ren f p) n (rn f t)(rn f l) u a)->derives K (same (rn f t)(rn f l) u a)):derives G (row p d t l).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply (go _ (fun i=>3+i)(Var 2)(Var 1)(Var 0));[intros X x;do 2 apply under;exact (push 3 (p 4) G X x)|apply under,here|apply here]. Qed.
End ArithmeticFusedSymbolicZeroSweepSyntax.
