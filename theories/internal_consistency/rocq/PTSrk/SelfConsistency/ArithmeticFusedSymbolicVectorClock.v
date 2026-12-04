(** An internal source-clock induction for bounded tuples. Coordinate zero
    is the occurrence clock. All remaining free variables of the tested
    formula are ambient parameters carried through the induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticFiniteSetActions ArithmeticGroundHornSyntax ArithmeticInductionSyntax
 ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseFormula
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSymbolicVectorClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition assignment k (params s:nat->term)i:=if i <? k then s i else params(i-k).
Definition value k A params s:=subst_formula (assignment k params s) A.
Lemma value_ren k A params s f:rename_formula f (value k A params s)=value k A (ren f params)(ren f s).
Proof. unfold value;rewrite ArithmeticFormulaActions.rename_subst_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold assignment,ren;destruct(i <? k);reflexivity. Qed.
Lemma value_sub k A params s f:subst_formula f (value k A params s)=value k A (sub f params)(sub f s).
Proof. unfold value;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold assignment,sub;destruct(i <? k);reflexivity. Qed.
Lemma value_ext k A p s q v (pe:forall i,p i=q i)(se:forall i,i<k->s i=v i):value k A p s=value k A q v.
Proof. unfold value;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;unfold assignment;destruct(i <? k)eqn:eq;[apply se,Nat.ltb_lt,eq|apply pe]. Qed.
Definition point k A params i (s:nat->term):=Imp (Eq (s 0)i)(value k A params s).
Definition row k bound A params i:=ArithmeticBoundedQuantifierBlocks.alls (S k) bound
 (point (S k) A (ren (fun j=>S k+j)params)(up (S k)i)Var).
Definition predicate k bound A params:=row k (shift_term bound) A (ren S params)(Var 0).
Lemma row_ren k B A p i f:rename_formula f (row k B A p i)=row k (rn f B)A(ren f p)(rn f i).
Proof.
 unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;unfold point;cbn [rename_formula];rewrite value_ren,ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;f_equal;apply value_ext.
 - intro j;apply ArithmeticBoundedClauseSyntax.up_rename.
 - intros j h;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h.
Qed.
Lemma row_sub k B A p i f:subst_formula f (row k B A p i)=row k (subst_term f B)A(sub f p)(subst_term f i).
Proof.
 unfold row;rewrite ArithmeticUniversalBlocks.block_subst;unfold point;cbn [subst_formula];rewrite value_sub,ArithmeticGroundHornSyntax.lifted_up.
 f_equal;f_equal;[f_equal;apply ArithmeticGroundHornSyntax.lifts_before;lia|apply value_ext].
 - intro j;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros j h;unfold sub;cbn [subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact h.
Qed.
Lemma row_ext k B A p q i (ext:forall j,p j=q j):row k B A p i=row k B A q i.
Proof. unfold row,point;f_equal;f_equal;apply value_ext;[intro j;unfold ren;rewrite ext;reflexivity|reflexivity]. Qed.
Lemma inst_row k B A p i:inst i(predicate k B A p)=row k B A p i.
Proof. unfold predicate,inst;rewrite row_sub,ArithmeticEquality.instantiate_shift_term;apply row_ext;intro j;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma next_row k B A p:subst_formula next_subst (predicate k B A p)=row k (shift_term B)A(ren S p)(Succ(Var 0)).
Proof. unfold predicate;rewrite row_sub,ArithmeticOrderDeductions.next_shift;apply row_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma bounded_row k B A p i (b:bounded A):bounded (row k B A p i).
Proof. unfold row,point;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply ArithmeticFiniteSetActions.substitution_bounded,b]. Qed.
Definition use G k B A p i s (all:derives G (row k B A p i))(clock:derives G (Eq (s 0)i))(fit:forall j,j<S k->derives G (Le (s j) B)):
 derives G (value (S k) A p s).
Proof. pose proof (ArithmeticUniversalBlocks.assigned (S k) G B _ s fit all) as h;unfold point in h;cbn [subst_formula] in h.
 rewrite value_sub,ArithmeticLocalAssignments.assign_up in h.
 assert (zero:subst_term (ArithmeticLocalAssignments.assign (S k)s)(Var 0)=s 0) by (apply ArithmeticLocalAssignments.assign_before;lia).
 rewrite zero in h. eapply (eq_rect _ (derives G) (imp_elim _ _ _ h clock));apply value_ext;
 [intro j;apply ArithmeticLocalAssignments.assign_up|intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj]. Qed.
Definition intro G k B A p i (go:forall J f s,mv G J f->(forall j,j<S k->derives J (Le (s j)(rn f B)))->derives J (Eq(s 0)(rn f i))->
 derives J (value (S k) A (ren f p)s)):derives G (row k B A p i).
Proof. unfold row;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set (f:=fun j=>S k+j).
 match goal with |-derives ?J _=>assert (m:mv G J f) by (intros F d;apply under,ArithmeticBoundedQuantifierBlocks.push;exact d) end.
 apply (go _ f Var m);[intros j hj;apply under,ArithmeticClauseAssignments.ArithmeticClauseAssignments.variable_bound;exact hj|apply here]. Qed.
Definition all G k B A p (b:bounded A)
 (z:derives G (row k B A p Zero))(step:forall J f i,mv G J f->derives J (row k (rn f B) A (ren f p)i)->derives J (row k (rn f B) A (ren f p)(Succ i))):
 derives G (All(predicate k B A p)).
Proof. apply ArithmeticOrderDeductions.induct;[apply bounded_row;exact b|rewrite inst_row;exact z|].
 rewrite next_row;apply all_intro,imp_intro. eapply (step _ S (Var 0));[intros F d;apply under,renaming;exact d|apply here]. Qed.
End ArithmeticFusedSymbolicVectorClock.
Print Assumptions ArithmeticFusedSymbolicVectorClock.all.
