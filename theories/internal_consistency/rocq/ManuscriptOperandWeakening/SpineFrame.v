(** Physical input certificate is the induction key. Both classifiers range
    over a fixed width, so a conversion can request its child's actual type. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticPairSquaring ArithmeticFormulaActions.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result Install.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Definition bank (e:env)i:=match i with 0=>e 6|6=>e 0|_=>e i end.
Definition source(e:env)c T:=CertificateLabels.paired(e 12)(e 13)((bank e)0)((bank e)1)(e 16)(e 17)(e 18)c(e 21)(e 22)T(e 25).
Definition edge(e:env) T U:=graph((bank e)6)((bank e)7)(e 26)T U.
Definition result(e:env)c U:=Result.proof_at(e 14)(e 15)((bank e)10)((bank e)11)(Succ(e 16))(e 19)(e 20)c(e 23)(e 24)U(e 25).
Definition matrix(e:env)c T U:=Imp(source e c T)(Imp(edge e T U)(result e c U)).
Definition schema(_:bool):=matrix(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma out_sub LV LH TV TH n D E c s h T g f:subst_formula f(Result.proof_at LV LH TV TH n D E c s h T g)=
 Result.proof_at(st f LV)(st f LH)(st f TV)(st f TH)(st f n)(st f D)(st f E)(st f c)(st f s)(st f h)(st f T)(st f g).
Proof. unfold Result.proof_at,BEx,CertificateLabels.paired,CertificateLabels.row,typed;cbn[subst_formula];rewrite !fact_subst;cbn[map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma at_fields b e c v:instance 2 schema b e c v=matrix e c(v 0)(v 1).
Proof. unfold instance,schema,matrix,source,edge,result,graph,ShiftFrame.raw,CertificateLabels.paired,CertificateLabels.row,typed;
 cbn[subst_formula];rewrite !fact_subst,out_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,matrix,source,edge,result,Result.proof_at,CertificateLabels.paired;
 repeat first[apply bounded_imp|apply bounded_and|apply fact_bounded|apply bounded_bex|constructor]. Qed.
Lemma result_ren e c U f:rename_formula f(result e c U)=result(act f e)(rename_term f c)(rename_term f U).
Proof. apply Result.proof_ren. Qed.
Lemma rekey G e c d T(E:derives G(Eq c d))(P:derives G(result e c T)):derives G(result e d T).
Proof. unfold result in *;eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ P);intros J f m p cost row;rewrite Result.proof_ren.
 eapply Result.put;[eapply right_equality;[apply multiplication;exact(m _ E)|exact cost]|exact row].
Qed.
Record frame G e:Type:=Frame {
 support:derives G(funded(bank e));
 source_labels:derives G(CertificateLabels.model(e 12)(e 13));
 target_labels:derives G(CertificateLabels.model(e 14)(e 15));
 target_room:derives G(Le(Workspace.price(e 0))(e 14));
 visible:Install.fit G(e 0)[Succ(e 16);e 19;e 20;e 23;e 24;e 25];
 cutoff:derives G(Le(e 26)(e 16)) }.
Arguments support {_ _}. Arguments source_labels {_ _}. Arguments target_labels {_ _}. Arguments target_room {_ _}.
Arguments visible {_ _}. Arguments cutoff {_ _}.
Lemma invoke G e d c T U(I:derives G(past(both 2 schema)e d))(lt:derives G(Le(Succ c)d))
 (s:derives G(source e c T))(h:derives G(edge e T U)):derives G(result e c U).
Proof. pose(v:=fun i=>nth i[T;U]Zero).
 pose proof(BoundedWalk.child G 2 schema true e d c v I lt ltac:(intros [|[|j]] l;first[exact(ShiftFrame.field _ _ _ _ _ 1 h)|exact(ShiftFrame.field _ _ _ _ _ 2 h)|lia]))as go.
 rewrite at_fields in go;exact(imp_elim _ _ _(imp_elim _ _ _ go s)h).
Qed.
