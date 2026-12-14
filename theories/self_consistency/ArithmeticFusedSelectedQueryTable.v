(** Finite Separation constructs the entire table of witnessed initial
    queries before the sweep. Both roles are read through the same table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryTable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource.ArithmeticFusedSelectedQuerySource.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation repl:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation truth:=ArithmeticFiniteSets.realizes.
Definition branch X w bit k:=exists_block 22 (width X w)(matrix (lift 22 X)(act (fun j=>22+j)w)bit(up 22 k)Var).
Definition value X w k:=Or (branch X w true k)(branch X w false k).
Definition predicate X w:=value (ren S X)(act S w)(Var 0).
Definition book X w tab:=truth (predicate X w)tab(Succ(cap X w)).
Lemma cap_ren X w f:rn f(cap X w)=cap (ren f X)(act f w).
Proof. unfold cap,ArithmeticFusedSelectedQuery.code;rewrite invoke_rename;reflexivity. Qed.
Lemma branch_ext X w v b k (W:forall i,w i=v i):branch X w b k=branch X v b k.
Proof. unfold branch,width;rewrite !W;f_equal;apply matrix_ext;[intro i;unfold act;rewrite W;reflexivity|reflexivity]. Qed.
Lemma branch_ren X w b k f:rename_formula f(branch X w b k)=branch (ren f X)(act f w)b(rn f k).
Proof. unfold branch;rewrite block_rename,matrix_ren,ren_lift,up_rename;f_equal;apply matrix_ext;
 [intro i;apply up_rename|intros j h;unfold act;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma branch_sub X w b k f:subst_formula f(branch X w b k)=branch (sub f X)(repl f w)b(st f k).
Proof. unfold branch;rewrite block_subst,matrix_sub,sub_lift,lifted_up;f_equal;apply matrix_ext;[intro i;apply lifted_up|intros j h;apply lifts_before;exact h]. Qed.
Lemma predicate_ren X w f:rename_formula (lift_rename f)(predicate X w)=predicate (ren f X)(act f w).
Proof. unfold predicate,value;cbn [rename_formula];rewrite !branch_ren,ren_shift;f_equal;apply branch_ext;intro i;apply rename_shift. Qed.
Lemma predicate_inst X w k:inst k (predicate X w)=value X w k.
Proof. unfold inst,predicate,value;cbn [subst_formula];rewrite !branch_sub,sub_shift;f_equal;apply branch_ext;intro i;apply instantiate_shift_term. Qed.
Lemma book_ren X w tab f:rename_formula f(book X w tab)=book (ren f X)(act f w)(rn f tab).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,predicate_ren;cbn [rename_term];rewrite cap_ren;reflexivity. Qed.
Lemma predicate_bounded X w:bounded (predicate X w).
Proof. unfold predicate,value;apply bounded_or;apply exists_bounded,matrix_bounded. Qed.
Theorem fresh G X w:derives G(BEx (ArithmeticFiniteSetActions.capacity(Succ(cap X w)))(book (ren S X)(act S w)(Var 0))).
Proof. pose proof (ArithmeticFiniteSets.separation G (predicate X w)(Succ(cap X w))(predicate_bounded X w)) as fresh0.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in fresh0;rewrite predicate_ren in fresh0.
 change (shift_term(Succ(cap X w))) with (Succ(rn S(cap X w))) in fresh0;rewrite cap_ren in fresh0;exact fresh0. Qed.
Definition pack G X w bit k s (S:derives G(matrix X w bit k s))(B:forall i,i<22->derives G(Le(s i)(width X w))):derives G(value X w k).
Proof.
 assert (one:derives G(branch X w bit k)).
 { eapply (ArithmeticWitnessAssignments.witnesses G 22 (width X w) _ s B).
   rewrite matrix_sub,assign_lift,assign_up;erewrite matrix_ext;[exact S|intro i;apply assign_up|intros i h;apply assign_before;exact h]. }
 destruct bit;[apply or_left|apply or_right];exact one.
Defined.
Lemma code_ren d n t l i j f:rn f(ArithmeticFusedSelectedQuery.code d n t l i j)=ArithmeticFusedSelectedQuery.code (rn f d)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. unfold ArithmeticFusedSelectedQuery.code;rewrite invoke_rename;reflexivity. Qed.
Definition open_branch G X w bit k result (V:derives G(branch X w bit k))
 (go:forall J f s,mv G J f->derives J(matrix (ren f X)(act f w)bit(rn f k)s)->derives J(rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact V];unfold raise;eapply (go _ (fun i=>22+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Theorem open_key G X w p d n t l i j result (M:derives G(book X w (p 29)))(C:p 30=cap X w)
 (K:derives G(ArithmeticFusedSelectedQuery.cell p d n t l i j))
 (go:forall J f b s,mv G J f->derives J(matrix (ren f X)(act f w)b(ArithmeticFusedSelectedQuery.code (rn f d)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j))s)->derives J(rename_formula f result)):derives G result.
Proof.
 assert (reader:derives G(truth (predicate X w)(p 29)(Succ(p 30)))) by (rewrite C;exact M).
 pose proof (ArithmeticFusedSelectedQuery.read G p _ d n t l i j reader K) as v;rewrite predicate_inst in v.
 eapply or_elim;[exact v| |];eapply open_branch;[apply here| |apply here|];intros J f s m source;rewrite code_ren in source.
 all:eapply (go J f _ s);[intros A h;apply m,under;exact h|exact source].
Qed.
End ArithmeticFusedSelectedQueryTable.
Print Assumptions ArithmeticFusedSelectedQueryTable.fresh.
Print Assumptions ArithmeticFusedSelectedQueryTable.open_key.
