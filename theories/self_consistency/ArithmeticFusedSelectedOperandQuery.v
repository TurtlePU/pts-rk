(** The expected product of an operand is an independent source query.
    Its grades belong to the operand's classifier. Both the typed caller
    and the two physical children still use their original single copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticContextInsertionSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedQueryTable ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedOperandQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation repl:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation pi:=(binary TPi). Local Abbreviation old:=ArithmeticFusedSelectedQuerySource.source. Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation truth:=ArithmeticFiniteSets.realizes.
Definition key (w s:fs):=code Zero (w 3)(s 18)(s 20)(s 25)(s 27).
Definition source X w (s:fs):=And(old X w s)(And(Eq(data s 0)(pi(s 22)(s 23)))
 (grades(obs X)(w 0)(w 1)(s 22)(s 23)(s 24)(s 25)(s 26)(s 27))).
Definition matrix X w k s:=And(Eq k(key w s))(source X w s).
Lemma source_ren X w s f:rename_formula f(source X w s)=source (ren f X)(act f w)(act f s).
Proof. unfold source;cbn [rename_formula];rewrite ArithmeticFusedSelectedQuerySource.source_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.
Lemma source_sub X w s f:subst_formula f(source X w s)=source (sub f X)(repl f w)(repl f s).
Proof. unfold source,grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn [subst_formula];
 rewrite ArithmeticFusedSelectedQuerySource.source_sub,!ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst;
 unfold unary;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma matrix_ext X w v k s t (W:forall i,w i=v i)(E:forall i,i<28->s i=t i):matrix X w k s=matrix X v k t.
Proof.
 pose proof (ArithmeticFusedSelectedQuerySource.matrix_ext X w v true Zero s t W ltac:(intros i h;apply E;lia)) as both.
 pose (prior:=f_equal (fun A=>match A with And _ rhs=>rhs|_=>Bot end) both).
 assert (base:old X w s=old X v t) by exact prior.
 unfold matrix,key,source,grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;
 rewrite base;unfold data;repeat rewrite W;repeat rewrite E by lia;reflexivity.
Qed.
Lemma matrix_ren X w k s f:rename_formula f(matrix X w k s)=matrix (ren f X)(act f w)(rn f k)(act f s).
Proof. unfold matrix,key;cbn [rename_formula];rewrite ArithmeticFusedSelectedQueryTable.code_ren,source_ren;reflexivity. Qed.
Lemma matrix_sub X w k s f:subst_formula f(matrix X w k s)=matrix (sub f X)(repl f w)(st f k)(repl f s).
Proof. unfold matrix,key,code;cbn [subst_formula];rewrite ArithmeticCallSyntax.invoke_subst,source_sub;reflexivity. Qed.
Lemma bounded_right A B (H:bounded(And A B)):bounded B.
Proof. inversion H;assumption. Qed.
Lemma matrix_bounded X w k s:bounded(matrix X w k s).
Proof. unfold matrix,source;apply bounded_and;[constructor|apply bounded_and;[exact (bounded_right _ _ (ArithmeticFusedSelectedQuerySource.matrix_bounded X w true Zero s))|]];
 unfold grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first [apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition value X w k:=exists_block 28 (width X w)(matrix (lift 28 X)(act(fun j=>28+j)w)(up 28 k)Var).
Definition predicate X w:=value (ren S X)(act S w)(Var 0).
Definition book X w table:=truth(predicate X w)table(Succ(cap X w)).
Lemma value_ext X w v k (E:forall i,w i=v i):value X w k=value X v k.
Proof. unfold value,width;repeat rewrite E;f_equal;apply matrix_ext;[intro i;unfold act;rewrite E;reflexivity|reflexivity]. Qed.
Lemma value_ren X w k f:rename_formula f(value X w k)=value(ren f X)(act f w)(rn f k).
Proof. unfold value;rewrite block_rename,matrix_ren,ren_lift,up_rename;f_equal;apply matrix_ext;
 [intro i;apply up_rename|intros i h;unfold act;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma value_sub X w k f:subst_formula f(value X w k)=value(sub f X)(repl f w)(st f k).
Proof. unfold value;rewrite block_subst,matrix_sub,sub_lift,lifted_up;f_equal;apply matrix_ext;[intro i;apply lifted_up|intros i h;apply lifts_before;exact h]. Qed.
Lemma predicate_ren X w f:rename_formula (lift_rename f)(predicate X w)=predicate(ren f X)(act f w).
Proof. unfold predicate;rewrite value_ren,ren_shift;apply value_ext;intro i;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma predicate_inst X w k:inst k(predicate X w)=value X w k.
Proof. unfold inst,predicate;rewrite value_sub,sub_shift;apply value_ext;intro i;apply instantiate_shift_term. Qed.
Lemma book_ren X w tab f:rename_formula f(book X w tab)=book (ren f X)(act f w)(rn f tab).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,predicate_ren;cbn [rename_term];rewrite ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity. Qed.
Theorem fresh G X w:derives G(BEx (ArithmeticFiniteSetActions.capacity(Succ(cap X w)))(book (ren S X)(act S w)(Var 0))).
Proof.
 pose proof (ArithmeticFiniteSets.separation G (predicate X w)(Succ(cap X w))ltac:(apply exists_bounded,matrix_bounded)) as new.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in new;rewrite predicate_ren in new.
 change (shift_term(Succ(cap X w))) with (Succ(rn S(cap X w))) in new;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in new;exact new.
Qed.
Definition put G X w k s (P:derives G(matrix X w k s))(B:forall i,i<28->derives G(Le(s i)(width X w))):derives G(value X w k).
Proof. eapply (ArithmeticWitnessAssignments.witnesses G 28 (width X w) _ s B).
 rewrite matrix_sub,assign_lift,assign_up;erewrite matrix_ext;[exact P|intro i;apply assign_up|intros i h;apply assign_before;exact h]. Defined.
Definition open_value G X w k result (V:derives G(value X w k))
 (go:forall J f s,mv G J f->derives J(matrix (ren f X)(act f w)(rn f k)s)->derives J(rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact V];unfold raise;eapply (go _ (fun i=>28+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticFusedSelectedOperandQuery.
Print Assumptions ArithmeticFusedSelectedOperandQuery.fresh.
