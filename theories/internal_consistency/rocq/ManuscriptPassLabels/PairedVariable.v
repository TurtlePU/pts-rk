(** Preserve the actual certificate-label pair at a fired variable-body
    link. The successor branch allocates just its canonical CVar label row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticSourceModelWitnesses
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticTypedVariable ArithmeticCallSyntax ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows GradeInduction.
From ManuscriptArithmeticPass Require Import Workspace DegreeProgram.
From ManuscriptPassPreservation Require Import VariableBeta VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation rn:=rename_term.
Definition entry L K p c:=CertificateLabels.paired L K(width p)(history p)(depth p)(types p)(grades p)c(subject p)(labels p)(classifier p)(grade p).
Definition result L K p:=ArithmeticBoundedQuantifierBlocks.exists_block 1 (width p)(entry(up 1 L)(up 1 K)(act(up 1)p)(Var 0)).
Lemma entry_ren L K p c f:rename_formula f(entry L K p c)=entry(rn f L)(rn f K)(act(rn f)p)(rn f c).
Proof. unfold entry,CertificateLabels.paired,CertificateLabels.row,typed;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma entry_sub L K p c f:subst_formula f(entry L K p c)=entry(subst_term f L)(subst_term f K)(act(subst_term f)p)(subst_term f c).
Proof. unfold entry,CertificateLabels.paired,CertificateLabels.row,typed;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma result_ren L K p f:rename_formula f(result L K p)=result(rn f L)(rn f K)(act(rn f)p).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,entry_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;f_equal;destruct p;unfold act;cbn [VariableBeta.width VariableBeta.history VariableBeta.service VariableBeta.raw VariableBeta.ceiling VariableBeta.depth VariableBeta.types VariableBeta.grades VariableBeta.domain VariableBeta.domain_grade VariableBeta.operand_proof VariableBeta.operand VariableBeta.marks VariableBeta.index VariableBeta.body_type VariableBeta.grade VariableBeta.classifier VariableBeta.subject VariableBeta.labels];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G L K p c (D:derives G(entry L K p c)):derives G(result L K p).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>c));[intros;exact(Workspace.field _ _ _ _ _ 3 (and_left _ _ _ D))|].
 rewrite entry_sub,!ArithmeticLocalAssignments.assign_up. replace (act (subst_term(ArithmeticLocalAssignments.assign 1(fun _=>c)))(act(up 1)p))with p.
 - exact D.
 - destruct p;unfold act;cbn [VariableBeta.width VariableBeta.history VariableBeta.service VariableBeta.raw VariableBeta.ceiling VariableBeta.depth VariableBeta.types VariableBeta.grades VariableBeta.domain VariableBeta.domain_grade VariableBeta.operand_proof VariableBeta.operand VariableBeta.marks VariableBeta.index VariableBeta.body_type VariableBeta.grade VariableBeta.classifier VariableBeta.subject VariableBeta.labels];rewrite !ArithmeticLocalAssignments.assign_up;reflexivity.
Qed.
Lemma mark_variable G L K j V (M:derives G(CertificateLabels.model L K))(B:derives G(Le j V))(F:derives G(Le(Workspace.price V)L)):
 derives G(CertificateLabels.row L K (proof_of j)(var j)).
Proof.
 apply CertificateLabels.var_row;[exact M|].
 pose(a:=fun _:nat=>j).
 pose proof(Workspace.pay G (invoke Tree[proof_of(Var 0);var(Var 0)]) a V ltac:(vm_compute;lia) (fun _=>B))as price.
 rewrite ArithmeticCallSyntax.invoke_subst in price;unfold proof_of,node,var in price;cbn [map] in price;
 rewrite !ArithmeticTypedVariable.unary_subst,TypingRows.codes_sub in price.
 exact(ArithmeticOrderDeductions.transitive _ _ _ _ price F).
Qed.
Lemma at_witness G L K p c j (M:derives G(CertificateLabels.model L K))(F:derives G(Le(Workspace.price(width p))L))
 (O:derives G(CertificateLabels.row L K(operand_proof p)(marks p)))(B:derives G(Le j(width p)))
 (P:derives G(VariableBeta.entry p c j)):derives G(entry L K p c).
Proof.
 apply and_intro;[exact(and_left _ _ _ P)|].
 eapply or_elim;[exact(and_right _ _ _ P)| |].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [operand_proof p;marks p]);[|apply under,O].
   split;[apply symmetry;eapply and_left,here|split;[apply symmetry;eapply and_right,and_right,here|exact tt]].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [proof_of j;var j]);[|apply under;exact(mark_variable _ _ _ _ _ M B F)].
   split;[apply symmetry;eapply and_left,here|split;[|exact tt]].
   apply symmetry;eapply transitivity;[eapply and_right,and_right,here|eapply and_left,and_right,here].
Qed.
Theorem preserve G L K p (M:derives G(CertificateLabels.model L K))(F:derives G(Le(Workspace.price(width p))L))
 (O:derives G(CertificateLabels.row L K(operand_proof p)(marks p)))(P:derives G(VariableBeta.result p)):
 derives G(result L K p).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact P].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_ren.
 match goal with |-derives (?A::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G (width p) A)end.
 pose proof(m _ M)as model0;unfold CertificateLabels.model in model0;
 rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in model0.
 pose proof(m _ F)as f;cbn [rename_formula]in f;unfold Workspace.price in f;rewrite ArithmeticTermTowerBounds.iterate_rename in f.
 pose proof(m _ O)as o;unfold CertificateLabels.row in o;rewrite fact_rename in o.
 apply(pack _ _ _ _ (Var 1));eapply(at_witness _ _ _ _ _ (Var 0));[exact model0|exact f|exact o|apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia|apply here].
Qed.
Definition sentence:=let p:=VariableBeta.act(up 2) VariableBeta.parameters_at in ArithmeticQuantifierBlocks.alls 25
 (Imp(environment p)(Imp(body p)(Imp(table(Var 5)(service p)(raw p)(Var 4))
 (Imp(firing p(Var 5)(Var 4)(Var 3)(Var 2))(Imp(CertificateLabels.model(Var 1)(Var 0))
 (Imp(Le(Workspace.price(width p))(Var 1))(Imp(CertificateLabels.row(Var 1)(Var 0)(operand_proof p)(marks p))
 (result(Var 1)(Var 0)p)))))))).
Theorem uniform:derives [] sentence.
Proof.
 do 25 apply all_intro;do 7 apply imp_intro;eapply preserve;
 [do 2 apply under;apply here|apply under,here|apply here|].
 eapply VariableBeta.from_link;[do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here].
Qed.
Print Assumptions uniform.
