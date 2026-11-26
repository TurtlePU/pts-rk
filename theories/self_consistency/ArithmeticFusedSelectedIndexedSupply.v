(** Purchase both fixed query tables and the two temporary induction
    tables from bounded separation and the least rank graph in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSupply ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticSelectedStampWitness
 ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedIndexedFinite
 ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedQuery ArithmeticFusedSelectedOperandStart
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedPath ArithmeticOffsetGradeRecovery ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedIndexedSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.raw_source_table. Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation off:=ArithmeticFusedSelectedPathSite.offset_table.
Local Abbreviation mod0:=ArithmeticRankedRedexCases.model_at. Local Abbreviation cost:=ArithmeticRankStampShiftSupply.size. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation table:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation typed:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation active:=ArithmeticFusedSelectedIndexedActivation.book.
Definition observer p Q U V:=ArithmeticFusedSelectedQueryPolicy.wire(ArithmeticFusedSelectedOperandStart.put(ArithmeticFusedSelectedQuery.store p Q V)U).
Definition tables X Z P w p Q U A B:=And(table X Z P w Q)(And(typed X Z w U)(And(active X Z P w A)(mod0(off(pars p)P B)))).
Lemma tables_ren X Z P w p Q U A B f:rename_formula f(tables X Z P w p Q U A B)=tables(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f Q)(rn f U)(rn f A)(rn f B).
Proof. unfold tables,active,mod0,off,ArithmeticOffsetGradeRecovery.table;cbn[rename_formula pars];rewrite ArithmeticFusedSelectedIndexedTable.book_ren,ArithmeticFusedSelectedTypedMarkQuery.book_ren,
 ArithmeticFusedSelectedIndexedFinite.book_ren,ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma book_ext family X Z P w v B(E:forall i,w i=v i):ArithmeticFusedSelectedIndexedFinite.book family X Z P w B=ArithmeticFusedSelectedIndexedFinite.book family X Z P v B.
Proof. unfold ArithmeticFusedSelectedIndexedFinite.book,ArithmeticFusedSelectedIndexedFinite.predicate;f_equal.
 - apply ArithmeticFusedSelectedIndexedFinite.value_ext;intro j;unfold rr;rewrite E;reflexivity.
 - unfold cap,width;repeat rewrite E;reflexivity.
Qed.
Local Ltac advance G J m fact0:=
 match goal with |-derives (?F::?L) _=>pose(J:=F::L);pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose proof(and_right _ _ _ (here L F))as fact0 end.
Theorem buy G X Z P w p result
 (go:forall J f Q U A B,mv G J f->derives J(tables(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)Q U A B)->derives J(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticFusedSelectedIndexedTable.fresh G X Z P w)|]. advance G J1 m1 q.
 pose(f1:=Datatypes.S);pose(f2:=fun j=>S(S j));pose(f3:=fun j=>S(f2 j));pose(f4:=fun j=>S(f3 j)).
 eapply ex_elim;[exact(ArithmeticFusedSelectedTypedMarkQuery.fresh J1(ren f1 X)(rn f1 Z)(rr f1 w))|]. advance J1 J2 m2 u.
 eapply ex_elim;[exact(ArithmeticFusedSelectedIndexedFinite.fresh ArithmeticFusedSelectedIndexedActivation.schema J2(ren f2 X)(rn f2 Z)(rp f2 P)(rr f2 w))|]. advance J2 J3 m3 a.
 eapply ex_elim;[exact(ArithmeticRankedRedexProgram.exists_model J3(rn f3(cost(rank p)(base P)))(rn f3(src P))(Succ(rn f3(base P))))|]. advance J3 J4 m4 b.
 pose(m12:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m1 m2);pose(m123:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m12 m3).
 pose(m234:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m2(ArithmeticSourceStageSelection.compose _ _ _ _ _ m3 m4)).
 pose(m34:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m3 m4).
 unfold shift_formula;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go J4 f4(Var 3)(Var 2)(Var 1)(Var 0)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m123 m4));apply and_intro.
 - pose proof(m234 _ q)as Q;change(derives J4(rename_formula f3(table(ren f1 X)(rn f1 Z)(rp f1 P)(rr f1 w)(Var 0))))in Q.
   rewrite ArithmeticFusedSelectedIndexedTable.book_ren,ren_comp,ArithmeticFusedSelectedPathStart.rp_comp,rename_term_comp in Q.
   unfold table in Q|-*;erewrite book_ext in Q;[exact Q|intro j;apply rename_term_comp].
 - apply and_intro.
   + pose proof(m34 _ u)as U;change(derives J4(rename_formula f2(typed(ren S(ren f1 X))(rn S(rn f1 Z))(rr S(rr f1 w))(Var 0))))in U.
     rewrite ArithmeticFusedSelectedTypedMarkQuery.book_ren,!ren_comp,!rename_term_comp in U.
     change(derives J4(typed(ren f4 X)(rn f4 Z)(rr f2(rr S(rr f1 w)))(Var 2)))in U;unfold typed in U|-*.
     assert(eq:cap(ren f4 X)(rr f2(rr S(rr f1 w)))=cap(ren f4 X)(rr f4 w))by(unfold cap,width,rr;rewrite !rename_term_comp;reflexivity).
     rewrite eq in U;exact U.
   + apply and_intro.
     * pose proof(m4 _ a)as A;change(derives J4(rename_formula S(active(ren S(ren f2 X))(rn S(rn f2 Z))(rp S(rp f2 P))(rr S(rr f2 w))(Var 0))))in A.
       unfold active in A|-*;rewrite ArithmeticFusedSelectedIndexedFinite.book_ren,!ren_comp,!ArithmeticFusedSelectedPathStart.rp_comp,!rename_term_comp in A.
       erewrite book_ext in A;[exact A|intro j;unfold rr;rewrite !rename_term_comp;reflexivity].
     * change(derives J4(ArithmeticRankedRedexProgram.model(rn S(rn f3(cost(rank p)(base P))))(rn S(rn f3(src P)))(Succ(rn S(rn f3(base P))))(Var 0)))in b.
       rewrite !rename_term_comp,ArithmeticRankStampShiftSupply.size_rename,ArithmeticUniformStampObservers.rank_ren in b;exact b.
Qed.
End ArithmeticFusedSelectedIndexedSupply.
Print Assumptions ArithmeticFusedSelectedIndexedSupply.buy.
