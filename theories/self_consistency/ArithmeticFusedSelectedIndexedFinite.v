(** Common finite comprehension for indexed source and activation witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedFinite.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation liftp:=ArithmeticOffsetSubstitutionSetup.up_parameters. Local Abbreviation truth:=ArithmeticFiniteSets.realizes.
Record schema:=Schema{
 count:nat;
 line:settings->term->ArithmeticOffsetSubstitutionSetup.parameters->fs->term->fs->formula;
 line_ext:forall X Z P w w' k s t,(forall j,w j=w' j)->(forall j,j<count->s j=t j)->line X Z P w k s=line X Z P w' k t;
 line_ren:forall X Z P w k s f,rename_formula f(line X Z P w k s)=line(ren f X)(rn f Z)(rp f P)(rr f w)(rn f k)(rr f s);
 line_sub:forall X Z P w k s f,subst_formula f(line X Z P w k s)=line(sub f X)(st f Z)(sp f P)(ss f w)(st f k)(ss f s);
 line_bounded:forall X Z P w k s,bounded(line X Z P w k s)
}.
Section Table.
Variable family:schema.
Local Notation arity:=(count family).
Local Notation relation:=(line family).
Definition value X Z P w k:=exists_block arity(width X w)(relation(lift arity X)(up arity Z)(liftp arity P)(rr(fun i=>arity+i)w)(up arity k)Var).
Definition predicate X Z P w:=value(ren S X)(shift_term Z)(rp S P)(rr S w)(Var 0).
Definition book X Z P w B:=truth(predicate X Z P w)B(Succ(cap X w)).
Lemma value_ext X Z P w v k (E:forall j,w j=v j):value X Z P w k=value X Z P v k.
Proof. unfold value,width;repeat rewrite E;f_equal;apply(line_ext family);[intro j;unfold rr;rewrite E;reflexivity|reflexivity]. Qed.
Lemma value_ren X Z P w k f:rename_formula f(value X Z P w k)=value(ren f X)(rn f Z)(rp f P)(rr f w)(rn f k).
Proof. unfold value;rewrite block_rename,(line_ren family),ren_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_rename,!up_rename;f_equal;apply(line_ext family);
 [intro j;apply up_rename|intros j H;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact H]. Qed.
Lemma value_sub X Z P w k f:subst_formula f(value X Z P w k)=value(sub f X)(st f Z)(sp f P)(ss f w)(st f k).
Proof. unfold value;rewrite block_subst,(line_sub family),sub_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_subst,!lifted_up;f_equal;apply(line_ext family);
 [intro j;apply lifted_up|intros j H;apply lifts_before;exact H]. Qed.
Lemma pred_ren X Z P w f:rename_formula(lift_rename f)(predicate X Z P w)=predicate(ren f X)(rn f Z)(rp f P)(rr f w).
Proof. unfold predicate;rewrite value_ren,ren_shift,ArithmeticOffsetSubstitutionSetup.parameters_shift,rename_shift;apply value_ext;intro j;apply rename_shift. Qed.
Lemma pred_inst X Z P w k:inst k(predicate X Z P w)=value X Z P w k.
Proof. unfold predicate,inst;rewrite value_sub,sub_shift,ArithmeticOffsetSubstitutionSetup.parameters_inst,instantiate_shift_term;apply value_ext;intro j;apply instantiate_shift_term. Qed.
Lemma book_ren X Z P w B f:rename_formula f(book X Z P w B)=book(ren f X)(rn f Z)(rp f P)(rr f w)(rn f B).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,pred_ren;cbn [rename_term];rewrite ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity. Qed.
Theorem fresh G X Z P w:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ(cap X w)))(book(ren S X)(shift_term Z)(rp S P)(rr S w)(Var 0))).
Proof. pose proof(ArithmeticFiniteSets.separation G(predicate X Z P w)(Succ(cap X w)) ltac:(apply exists_bounded,(line_bounded family)))as H.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in H;rewrite pred_ren in H.
 change(shift_term(Succ(cap X w)))with(Succ(rn S(cap X w)))in H;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in H;exact H. Qed.
Definition put G X Z P w k s (D:derives G(relation X Z P w k s))(room:forall j,j<arity->derives G(Le(s j)(width X w))):derives G(value X Z P w k).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G arity(width X w)_ s room);rewrite (line_sub family),assign_lift,ArithmeticOffsetSubstitutionSetup.parameters_assign,!assign_up;
 erewrite(line_ext family);[exact D|intro i;apply assign_up|intros j H;apply assign_before;exact H]. Qed.
Definition open_value G X Z P w k result (B:derives G(value X Z P w k))
 (go:forall K f s,mv G K f->derives K(relation(ren f X)(rn f Z)(rp f P)(rr f w)(rn f k)s)->derives K(rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact B];unfold raise;eapply(go _ (fun i=>arity+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End Table.
End ArithmeticFusedSelectedIndexedFinite.
Print Assumptions ArithmeticFusedSelectedIndexedFinite.fresh.
