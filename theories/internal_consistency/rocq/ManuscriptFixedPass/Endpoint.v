(** Starting just from original scoped terms, EA allocates the service and
    its actual 36-clause history. Both models are available to clients. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFiniteSetActions ArithmeticBoundedBlockMapping
 ArithmeticQuantifierBlocks ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews PassRows.
From ManuscriptFixedPass Require Export Allocation.
From ManuscriptFixedPass Require Import Resources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation sh:=shift_term. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Opaque store service table.
Definition history z R d n s h:=BEx(cap(Succ(store z)))
 (And(table(sh(store z))(sh(service z))(sh R)(Var 0))
      (output(sh z)(sh R)(Var 0)(sh d)(sh n)(sh s)(sh h))).
Definition result z d n s h:=BEx(cap(Succ(service z)))
 (And(old(sh(service z))(Var 0))(history(sh z)(Var 0)(sh d)(sh n)(sh s)(sh h))).
Lemma with_service G z original d n s h R (I:derives G(input z original d n s h))(raw:derives G(old(service z)R)):
 derives G(history z R d n s h).
Proof.
 unfold history;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(DegreeProgram.exists_table G(store z)(service z)R)].
 apply and_intro;[apply here|].
 match goal with |-derives (?F::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G (cap(Succ(store z)))F) end.
 eapply(in_service _ (sh z)(sh original));[pose proof(m _ I)as i;rewrite input_ren in i;exact i|].
 apply and_intro.
 - pose proof(m _ raw)as r;rewrite (Allocation.old_ren (service z) R),(service_ren z) in r;exact r.
 - unfold shift_term;rewrite <-(store_ren z Datatypes.S),<-(service_ren z Datatypes.S);apply here.
Qed.
Theorem construct G z original d n s h (I:derives G(input z original d n s h)):derives G(result z d n s h).
Proof.
 unfold result;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ArithmeticOriginalModelExistence.exists_model G(service z)(Succ(service z)))].
 apply and_intro;[apply here|].
 match goal with |-derives (?F::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G (cap(Succ(service z))) F) end.
 eapply(with_service _ (sh z)(sh original));[pose proof(m _ I)as i;rewrite input_ren in i;exact i|].
 unfold shift_term;rewrite <-(service_ren z Datatypes.S);apply here.
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 6
 (Imp(input(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0))(result(Var 5)(Var 3)(Var 2)(Var 1)(Var 0))).
Theorem universal:derives [] sentence.
Proof. do 6 apply all_intro;apply imp_intro;eapply construct,here. Qed.
Print Assumptions construct.
Print Assumptions universal.
