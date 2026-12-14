(** Return the actual service scopes and the pass row while hiding the
    receiver, substitution and two quantitative tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticSourceModelWitnesses
 ArithmeticSubstitutionComposition ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport
 ArithmeticOriginalModelExistence ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Layers Packets PassFunding.
From ManuscriptFixedPass Require Import Measures Resources FixedRun.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Opaque small scratch service store counts support table.
Definition input z original d n s h:=And(Le d z)(And(old z original)(And(sc z original n s)(sc z original n h))).
Definition installed z R H:=And(old(service z)R)(table(store z)(service z)R H).
Definition output z R H d n s h:=packet(store z)H(service z)R n Tree[d;s;h].
Lemma input_ren z original d n s h f:rename_formula f(input z original d n s h)=
 input(rn f z)(rn f original)(rn f d)(rn f n)(rn f s)(rn f h).
Proof. unfold input,old;cbn [rename_formula];rewrite model_rename,!sc_ren;reflexivity. Qed.
Lemma installed_ren z R H f:rename_formula f(installed z R H)=installed(rn f z)(rn f R)(rn f H).
Proof.
 change (And(rename_formula f(model(service z)R(Succ(service z))))(rename_formula f(table(store z)(service z)R H))=
   And(model(service(rn f z))(rn f R)(Succ(service(rn f z))))(table(store(rn f z))(service(rn f z))(rn f R)(rn f H))).
 rewrite (model_rename (service z) R (Succ(service z)) f).
 rewrite (table_ren (store z) (service z) R H f).
 match goal with |- _ = ?rhs => change (And(model(rn f(service z))(rn f R)(Succ(rn f(service z))))(table(rn f(store z))(rn f(service z))(rn f R)(rn f H))=rhs) end.
 rewrite (service_ren z f),(store_ren z f);reflexivity.
Qed.
Lemma output_ren z R H d n s h f:rename_formula f(output z R H d n s h)=output(rn f z)(rn f R)(rn f H)(rn f d)(rn f n)(rn f s)(rn f h).
Proof. unfold output;rewrite packet_ren. rewrite (store_ren z f),(service_ren z f);reflexivity. Qed.
Lemma scratch_ren z f:rn f(scratch z)=scratch(rn f z).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,scratch_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma counts_ren z f:rn f(counts z)=counts(rn f z).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,counts_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma support_ren z f:rn f(support z)=support(rn f z).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,support_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma deliver G e n s h (F:derives G(ready e))(A:derives G(answer e n s h)):derives G(output(e 0)(e 5)(e 6)(e 1)n s h).
Proof.
 eapply(open_packet _ _ _ _ _ _ _ _ _ A);intros J f m x y c row X Y C;rewrite output_ren,?store_ren,?service_ren.
 rewrite store_ren in row;rewrite small_ren in X,Y;cbn [rename_term] in C;rewrite small_ren in C.
 pose proof(m _ F)as FF;rewrite ready_ren in FF;pose(E:=map_env f e);pose(L:=layer_at J E FF).
 apply pack with(x:=x)(y:=y)(c:=c);[exact row|exact(retain _ _ L _ _ X)|exact(retain _ _ L _ _ Y)|].
 eapply transitive;[exact C|exact(prev_dest _ _ L)].
Qed.
Definition slots z original d R H S T N P i:=nth i [z;d;original;S;T;R;H;N;P] Zero.
Lemma all_tables G z original d n s h R H S T N P
 (I:derives G(input z original d n s h))(D:derives G(installed z R H))
 (sM:derives G(old(small z)S))(tM:derives G(old(scratch z)T))
 (num:derives G(ArithmeticTermNodesProgram.model(counts z)N))(sorts:derives G(ArithmeticWorkerBodySortSupport.model(support z)P)):
 derives G(output z R H d n s h).
Proof.
 pose(e:=slots z original d R H S T N P).
 assert(F:derives G(ready e)).
 { unfold ready,e,slots;cbn [nth];apply and_intro;[exact(and_left _ _ _ I)|].
   apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ I))|].
   apply and_intro;[exact sM|apply and_intro;[exact tM|]].
   apply and_intro;[exact(and_left _ _ _ D)|apply and_intro;[exact(and_right _ _ _ D)|apply and_intro;assumption]]. }
 apply(deliver G e n s h F). exact(FixedRun.run G e n s h F (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ I)))
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ I)))).
Qed.
Lemma old_ren W R f:rename_formula f(old W R)=old(rn f W)(rn f R).
Proof. exact(model_rename W R (Succ W) f). Qed.
Local Ltac lift m h:=let v:=fresh in pose proof(m _ h)as v;
 lazymatch type of h with
 | derives _ (input ?z ?o ?d ?n ?s ?t)=>rewrite (input_ren z o d n s t) in v
 | derives _ (installed ?z ?R ?H)=>rewrite (installed_ren z R H) in v
 | derives _ (old(small ?z)?R)=>rewrite (old_ren (small z) R),(small_ren z) in v
 | derives _ (old(scratch ?z)?R)=>rewrite (old_ren (scratch z) R),(scratch_ren z) in v
 | derives _ (ArithmeticTermNodesProgram.model(counts ?z)?N)=>rewrite (ArithmeticTermNodesProgram.model_rename (counts z) N),(counts_ren z) in v
 end;exact v.
Lemma with_counts G z original d n s h R H S T N
 (I:derives G(input z original d n s h))(D:derives G(installed z R H))
 (sM:derives G(old(small z)S))(tM:derives G(old(scratch z)T))(num:derives G(ArithmeticTermNodesProgram.model(counts z)N)):
 derives G(output z R H d n s h).
Proof.
 eapply ex_elim;[exact(ArithmeticWorkerBodySortSupport.exists_model G(support z))|].
 unfold shift_formula;rewrite output_ren.
 match goal with |-derives (?F::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F) end.
 apply(all_tables _ (sh z)(sh original)(sh d)(sh n)(sh s)(sh h)(sh R)(sh H)(sh S)(sh T)(sh N)(Var 0));
 [lift m I|lift m D|lift m sM|lift m tM|lift m num|unfold shift_term;rewrite <-(support_ren z Datatypes.S);eapply and_right;apply here].
Qed.
Lemma with_sub G z original d n s h R H S T
 (I:derives G(input z original d n s h))(D:derives G(installed z R H))
 (sM:derives G(old(small z)S))(tM:derives G(old(scratch z)T)):derives G(output z R H d n s h).
Proof.
 eapply ex_elim;[exact(ArithmeticTermNodesProgram.exists_model G(counts z))|].
 unfold shift_formula;rewrite output_ren.
 match goal with |-derives (?F::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F) end.
 apply(with_counts _ (sh z)(sh original)(sh d)(sh n)(sh s)(sh h)(sh R)(sh H)(sh S)(sh T)(Var 0));
 [lift m I|lift m D|lift m sM|lift m tM|unfold shift_term;rewrite <-(counts_ren z Datatypes.S);eapply and_right;apply here].
Qed.
Lemma with_receiver G z original d n s h R H S (I:derives G(input z original d n s h))(D:derives G(installed z R H))
 (sM:derives G(old(small z)S)):derives G(output z R H d n s h).
Proof.
 eapply(PassFunding.open_original G(scratch z));intros J f m T tM bound;rewrite output_ren.
 apply(with_sub J (rn f z)(rn f original)(rn f d)(rn f n)(rn f s)(rn f h)(rn f R)(rn f H)(rn f S)T);
 [lift m I|lift m D|lift m sM|rewrite scratch_ren in tM;exact tM].
Qed.
Theorem in_service G z original d n s h R H (I:derives G(input z original d n s h))(D:derives G(installed z R H)):
 derives G(output z R H d n s h).
Proof.
 eapply(PassFunding.open_original G(small z));intros J f m S sM bound;rewrite output_ren.
 apply(with_receiver J (rn f z)(rn f original)(rn f d)(rn f n)(rn f s)(rn f h)(rn f R)(rn f H) S);
 [lift m I|lift m D|rewrite small_ren in sM;exact sM].
Qed.
Print Assumptions in_service.
