(** One finite table of rooted, typed physical queries at every reachable
    cutoff. It is constructed by bounded Separation before any lookup.
    The role is recovered from the witnessing original application row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedPathQuery ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedPathTable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedPathQuery.ArithmeticFusedSelectedPathQuery.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation liftp:=ArithmeticOffsetSubstitutionSetup.up_parameters. Local Abbreviation truth:=ArithmeticFiniteSets.realizes.
Definition branch X P w r k:=exists_block 33(width X w)(matrix(lift 33 X)(liftp 33 P)(rr(fun i=>33+i)w)r(up 33 k)Var).
Definition value X P w k:=Or(branch X P w Function k)(Or(branch X P w Argument k)(branch X P w Caller k)).
Definition predicate X P w:=value(ren S X)(rp S P)(rr S w)(Var 0).
Definition book X P w Z:=truth(predicate X P w)Z(Succ(cap X w)).
Lemma branch_ext X P w v r k (E:forall j,w j=v j):branch X P w r k=branch X P v r k.
Proof. unfold branch,width;repeat rewrite E;f_equal;apply matrix_ext;[intro j;unfold rr;rewrite E;reflexivity|reflexivity]. Qed.
Lemma branch_ren X P w r k f:rename_formula f(branch X P w r k)=branch(ren f X)(rp f P)(rr f w)r(rn f k).
Proof. unfold branch;rewrite block_rename,matrix_ren,ren_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_rename,up_rename;f_equal;apply matrix_ext;
 [intro j;apply up_rename|intros j H;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact H]. Qed.
Lemma branch_sub X P w r k f:subst_formula f(branch X P w r k)=branch(sub f X)(sp f P)(ss f w)r(st f k).
Proof. unfold branch;rewrite block_subst,matrix_sub,sub_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_subst,lifted_up;f_equal;apply matrix_ext;
 [intro j;apply lifted_up|intros j H;apply lifts_before;exact H]. Qed.
Lemma pred_ren X P w f:rename_formula(lift_rename f)(predicate X P w)=predicate(ren f X)(rp f P)(rr f w).
Proof. unfold predicate,value;cbn [rename_formula];rewrite !branch_ren,ren_shift,ArithmeticOffsetSubstitutionSetup.parameters_shift;f_equal;[|f_equal];apply branch_ext;intro j;apply rename_shift. Qed.
Lemma pred_inst X P w k:inst k(predicate X P w)=value X P w k.
Proof. unfold inst,predicate,value;cbn [subst_formula];rewrite !branch_sub,sub_shift,ArithmeticOffsetSubstitutionSetup.parameters_inst;f_equal;[|f_equal];apply branch_ext;intro j;apply instantiate_shift_term. Qed.
Lemma book_ren X P w Z f:rename_formula f(book X P w Z)=book(ren f X)(rp f P)(rr f w)(rn f Z).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,pred_ren;cbn [rename_term];rewrite ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity. Qed.
Theorem fresh G X P w:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ(cap X w)))(book(ren S X)(rp S P)(rr S w)(Var 0))).
Proof. pose proof(ArithmeticFiniteSets.separation G(predicate X P w)(Succ(cap X w)) ltac:(unfold predicate,value;repeat first[apply bounded_or|apply exists_bounded,matrix_bounded]))as H.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in H;rewrite pred_ren in H.
 change(shift_term(Succ(cap X w)))with(Succ(rn S(cap X w)))in H;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in H;exact H. Qed.
Definition put G X P w r k s (D:derives G(matrix X P w r k s))(rooms:forall j,j<33->derives G(Le(s j)(width X w))):derives G(value X P w k).
Proof.
 assert (B:derives G(branch X P w r k)).
 { eapply(ArithmeticWitnessAssignments.witnesses G 33(width X w)_ s rooms).
   rewrite matrix_sub,assign_lift,ArithmeticOffsetSubstitutionSetup.parameters_assign,assign_up;erewrite matrix_ext;[exact D|intro i;apply assign_up|intros j H;apply assign_before;exact H]. }
 destruct r;[apply or_left|apply or_right,or_left|apply or_right,or_right];exact B.
Qed.
Definition in_branch G X P w r k result (B:derives G(branch X P w r k))
 (go:forall J f s,mv G J f->derives J(matrix(ren f X)(rp f P)(rr f w)r(rn f k)s)->derives J(rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact B];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>33+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Theorem read G X P w p d n t l i j result (M:derives G(book X P w(p 29)))(E:p 30=cap X w)(K:derives G(ArithmeticFusedSelectedQuery.cell p d n t l i j))
 (go:forall J f r s,mv G J f->derives J(matrix(ren f X)(rp f P)(rr f w)r(ArithmeticFusedSelectedQuery.code(rn f d)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j))s)->derives J(rename_formula f result)):
 derives G result.
Proof.
 assert(B:derives G(truth(predicate X P w)(p 29)(Succ(p 30))))by(rewrite E;exact M).
 pose proof(ArithmeticFusedSelectedQuery.read G p _ d n t l i j B K)as Q;rewrite pred_inst in Q.
 eapply or_elim;[exact Q| |eapply or_elim;[apply here| |]].
 all:eapply in_branch;[apply here|];intros J f s m H;rewrite ArithmeticFusedSelectedQueryTable.code_ren in H.
 all:eapply(go J f _ s);[intros A a;first[apply m,under;exact a|apply m,under,under;exact a]|exact H].
Qed.
End ArithmeticFusedSelectedPathTable.
Print Assumptions ArithmeticFusedSelectedPathTable.fresh.
Print Assumptions ArithmeticFusedSelectedPathTable.read.
