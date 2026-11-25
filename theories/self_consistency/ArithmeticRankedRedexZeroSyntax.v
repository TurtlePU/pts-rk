(** The zero-cap test projects a graded occurrence to the original normal and
    atomic-normal relations. All auxiliary occurrence fields are bounded by
    the graded table's own carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticNormalCarrier ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.
Module ArithmeticRankedRedexZeroSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry.
Local Abbreviation nf:=ArithmeticNormalizedFacts.fact.
Local Abbreviation nq:=ArithmeticNormalizedProgram.query.
Local Abbreviation N:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation A:=ArithmeticNormalizedProgram.AtomicNormal.
Definition result (p:fs) n t h:=And (nf (p 7) (Succ (p 6)) N [n;t]) (Imp (Eq h Zero) (nf (p 7) (Succ (p 6)) A [n;t])).
Definition limit:=ArithmeticNormalCarrier.limit.
Definition models (p:fs):=And (ArithmeticRankedRedexCases.model_at p) (And (ArithmeticNormalizedFacts.model (p 6) (p 2) (p 3) (p 7) (Succ (p 6))) (Le (limit (p 0)) (p 6))).
Definition point p n t l g h:=Imp (entry p Zero n t l g h) (result p n t h).
Definition at_code (p:fs) t:=alls 4 (p 0) (point (ren (fun i=>4+i) p) (Var 3) (up 4 t) (Var 2) (Var 1) (Var 0)).
Definition property p:=at_code (ren S p) (Var 0).
Lemma result_rename p n t h f:rename_formula f (result p n t h)=result (ren f p) (rename_term f n) (rename_term f t) (rename_term f h).
Proof. unfold result;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma result_subst p n t h f:subst_formula f (result p n t h)=result (sub f p) (subst_term f n) (subst_term f t) (subst_term f h).
Proof. unfold result,nf;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma models_rename p f:rename_formula f (models p)=models (ren f p).
Proof. unfold models,ArithmeticRankedRedexCases.model_at,limit;cbn [rename_formula rename_term];rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticNormalCarrier.limit_rename;reflexivity. Qed.
Lemma point_ext p q n t l g h (E:forall i,p i=q i):point p n t l g h=point q n t l g h.
Proof. unfold point,entry,result;rewrite (E 0),(E 1),(E 6),(E 7);reflexivity. Qed.
Lemma point_rename p n t l g h f:rename_formula f (point p n t l g h)=point (ren f p) (rename_term f n) (rename_term f t) (rename_term f l) (rename_term f g) (rename_term f h).
Proof. unfold point,entry;cbn [rename_formula];rewrite ArithmeticRankedRedexProgram.fact_rename,result_rename;reflexivity. Qed.
Lemma point_subst p n t l g h f:subst_formula f (point p n t l g h)=point (sub f p) (subst_term f n) (subst_term f t) (subst_term f l) (subst_term f g) (subst_term f h).
Proof. unfold point,entry;cbn [subst_formula];rewrite ArithmeticRankedRedexProgram.fact_subst,result_subst;reflexivity. Qed.
Lemma at_ext p q t (E:forall i,p i=q i):at_code p t=at_code q t.
Proof. unfold at_code;rewrite (E 0);f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma at_rename p t f:rename_formula f (at_code p t)=at_code (ren f p) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma at_subst p t f:subst_formula f (at_code p t)=at_code (sub f p) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst p t:inst t (property p)=at_code p t.
Proof. unfold property,inst;rewrite at_subst;apply at_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_rename p f:rename_formula (lift_rename f) (property p)=property (ren f p).
Proof. unfold property;rewrite at_rename;apply at_ext;intro i;apply rename_shift. Qed.
Definition use G p t n l g h (P:derives G (at_code p t)) (E:derives G (entry p Zero n t l g h)):derives G (result p n t h).
Proof.
 pose (s:=fun i=>match i with 0=>h|1=>g|2=>l|_=>n end).
 assert (B:forall i,i<4->derives G (Le (s i) (p 0))) by (intros [|[|[|[|i]]]] H;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [Zero;n;t;l;g;h] 5 E)|exact (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [Zero;n;t;l;g;h] 4 E)|exact (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [Zero;n;t;l;g;h] 3 E)|exact (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [Zero;n;t;l;g;h] 1 E)]).
 pose proof (assigned 4 G (p 0) _ s B P) as r;rewrite point_subst,assign_up,(point_ext _ p _ _ _ _ _ (fun i=>assign_up 4 s (p i))) in r;exact (imp_elim _ _ _ r E).
Defined.
Definition child G p t n a l g h (I:derives G (before (property p) t)) (B:derives G (Le (Succ a) t)) (E:derives G (entry p Zero n a l g h)):derives G (result p n a h).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a I B) as z;rewrite property_inst in z;exact (use _ _ _ _ _ _ _ z E). Defined.
End ArithmeticRankedRedexZeroSyntax.
