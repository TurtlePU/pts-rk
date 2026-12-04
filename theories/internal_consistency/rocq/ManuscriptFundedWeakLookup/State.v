(** Lookup maps along the detached prefix and the active weakening tape. The
    implications let a final destination context certify its own ancestors. *)
From Stdlib Require Export List Lia.
From ManuscriptFundedLookup Require Export Digit Tape.
From ManuscriptCutOffset Require Export Actions Bank Hidden Allocate.
From ManuscriptCutTip Require Export TipState Step.
From ManuscriptFormationGraph Require Export CutSpine.
From ManuscriptObservationCost Require Export BoundedWalk.
From ManuscriptPassRounds Require Export RoundPath.
From PTSrk.SelfConsistency Require Export ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupOperations
 ArithmeticOffsetPrefixLookup ArithmeticOffsetLookupExtension ArithmeticOffsetLookupBudget
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticFormulaSubstitution ArithmeticOffsetSubstitutionCarrier ArithmeticFusedSymbolicVectorEquality
 ArithmeticContextSuccessorView ArithmeticContextSerialization ArithmeticScopeSerialization ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Definition aux(p:env) j:=p(9+j).
Definition P(p:env):=Bank.instance(p 0)(p 2)(p 3)(aux p).
Definition mapping p D E k d:=ArithmeticOffsetLookupSyntax.mapped(P p)(p 0)(p 1)(p 2)(p 3) D E k d.
(** Slots 4/5 carry the compact receiver for the final context, 6 the
    original depth, 7 the fixed length of the detached prefix, 8 its root. *)
Definition old (p:env) i D:=row(p 0)(p 1) Context[Add(p 6)i;D].
Definition dest (pre:bool)(p:env)i E:=row(p 4)(p 5) Context[Add(if pre then p 6 else Add(p 6)(p 7))i;E].
Definition claim (pre:bool) p (v:env)i:=
 if pre then Imp(dest true p i(v 3))(mapping p(p 8)(v 3)Zero i)
 else And(Eq(v 4)(p 7))(Imp(old p i(v 1))(Imp(dest false p i(v 3))(mapping p(v 1)(v 3)i(p 7)))).
Definition test pre:=claim pre(tailvars 6)Var(Var 5).
Lemma map_sub p D E k d f:subst_formula f(mapping p D E k d)=
 mapping(mapped(subst_term f)p)(subst_term f D)(subst_term f E)(subst_term f k)(subst_term f d).
Proof.
 unfold mapping;rewrite ArithmeticOffsetLookupSyntax.mapped_subst.
 unfold ArithmeticOffsetLookupSyntax.mapped,ArithmeticOffsetLookupSyntax.bound,ArithmeticOffsetLookupSyntax.point,
 ArithmeticOffsetSubstitutionSyntax.offset,ArithmeticOffsetSubstitutionSetup.up_parameters.
 unfold P,Bank.instance;cbn [ArithmeticOffsetSubstitutionSetup.source_bound ArithmeticOffsetSubstitutionSetup.offset_bound
 ArithmeticOffsetSubstitutionSetup.coherence ArithmeticOffsetSubstitutionSetup.offset_table
 ArithmeticOffsetShiftCoherenceSetup.offset_bound ArithmeticOffsetShiftCoherenceSetup.offset_table
 ArithmeticOffsetSubstitutionSetup.subst_parameters ArithmeticOffsetSubstitutionSetup.rename_parameters
 ArithmeticOffsetSubstitutionSetup.map_parameters ArithmeticOffsetShiftCoherenceSetup.map_parameters].
 unfold Bank.images,Bank.source;rewrite ArithmeticOffsetShiftEnvelopes.limit_subst,!ArithmeticScopeCarrier.scope_limit_subst;reflexivity.
Qed.
Lemma literal pre p v i:Digit.holds(test pre)p v i=claim pre p v i.
Proof. destruct pre;unfold Digit.holds,test,RoundLogic.call at 1;unfold claim,old,dest;cbn [subst_formula];
 rewrite !fact_subst,map_sub;reflexivity. Qed.
Lemma small pre:bounded(test pre).
Proof. destruct pre;unfold test,claim;repeat first[apply ArithmeticOffsetLookupSyntax.mapped_bounded|apply fact_bounded|constructor]. Qed.
Lemma respects A:Digit.respects A.
Proof.
 intros G p v w i same h.
 pose(l:=fields[v 0;v 1;v 2;v 3;v 4;i]p);pose(r:=fields[w 0;w 1;w 2;w 3;w 4;i]p).
 assert(eq:forall z,z<6->derives G(Eq(l z)(r z))).
 { intros [|[|[|[|[|[|j]]]]]] lt.
   - exact(TipState.coordinate G v w 0 ltac:(lia)same).
   - exact(TipState.coordinate G v w 1 ltac:(lia)same).
   - exact(TipState.coordinate G v w 2 ltac:(lia)same).
   - exact(TipState.coordinate G v w 3 ltac:(lia)same).
   - exact(TipState.coordinate G v w 4 ltac:(lia)same).
   - apply eq_reflexivity.
   - lia. }
 pose(m:=ArithmeticFusedSymbolicVectorEquality.prefix G 6 l r A eq h).
 unfold Digit.holds,RoundLogic.call;erewrite <-ArithmeticFormulaSubstitution.subst_formula_ext;[exact m|].
 intros [|[|[|[|[|[|j]]]]]];reflexivity.
Qed.
Print Assumptions respects.
