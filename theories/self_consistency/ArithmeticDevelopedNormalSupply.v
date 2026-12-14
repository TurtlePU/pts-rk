(** The fixed observer for normal query sources is allocated entirely
    within EA, once at the carrier of the physical history. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticRankedRedexProgram ArithmeticRankedCompactRows
 ArithmeticRankStampShiftSupply ArithmeticUniformStampObservers ArithmeticScopeCarrier ArithmeticOffsetShiftProgram ArithmeticFusedOccurrenceCopyOffsetEdge
 ArithmeticDevelopedNormalObserver ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCallSyntax.
Module ArithmeticDevelopedNormalSupply.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation raw:=ArithmeticCheckerFacts.model. Local Abbreviation ranks:=ArithmeticRankedRedexProgram.model. Local Abbreviation offsets:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity. Local Abbreviation size:=ArithmeticRankStampShiftSupply.size.
Definition raw_table G W X (go:forall J f R,ext G J f->derives J(Le R(cap(Succ(rn f W))))->derives J(raw(rn f W)R(Succ(rn f W)))->derives J(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G W(Succ W))|].
 eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition rank_table G V R m X (go:forall J f Z,ext G J f->derives J(ranks(rn f V)(rn f R)(rn f m)Z)->derives J(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact(ArithmeticRankedRedexProgram.exists_model G V R m)|].
 eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Defined.
Definition offset_table G O Y X (go:forall J f U,ext G J f->derives J(Le U(cap(Succ(rn f O))))->derives J(offsets(rn f O)(rn f Y)(Succ(rn f O))U(Succ(rn f O)))->derives J(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact(ArithmeticOffsetShiftProgram.exists_model G O Y(Succ O)(Succ O))|].
 eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Local Abbreviation W:=ArithmeticFusedOccurrenceCopyOffsetEdge.base. Local Abbreviation O:=ArithmeticFusedOccurrenceCopyOffsetEdge.size.
Local Abbreviation room:=ArithmeticDevelopedNormalObserver.room. Local Abbreviation carrier:=ArithmeticDevelopedNormalObserver.carrier.
Lemma width_ren p f:rn f(W p)=W(ren f p).
Proof. unfold W;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma carrier_ren p f:rn f(carrier p)=carrier(ren f p).
Proof. unfold carrier,ArithmeticRankedCompactRows.cap,ArithmeticRankedRedexProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [List.map];unfold room;cbn [rename_term];rewrite width_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Local Ltac simplify:=repeat first[rewrite ArithmeticDomainSyntax.rename_formula_comp|rewrite rename_term_comp|rewrite ArithmeticRankStampShiftSupply.size_rename|rewrite width_ren|rewrite carrier_ren|rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren].
Local Ltac move_input m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition finish G p R Z T X (raw0:derives G(raw(W p)R(Succ(W p))))(rank0:derives G(ranks(carrier p)R(Succ(W p))Z))
 (tmp:derives G(ranks(size(carrier p)(W p))R(Succ(W p))T))
 (go:forall J f R Z Y U T,ext G J f->ArithmeticDevelopedNormalObserver.observer J(ren f p)R Z Y U T->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(raw_table G(O p));intros J f Y mv by0 y0.
 eapply(offset_table J(rn f(O p))Y);intros K g U more bu u0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(mg:=join _ _ _ _ _ mv more);pose(fg:=fun k=>g(f k)).
 eapply(go K fg(rn fg R)(rn fg Z)(rn g Y)U(rn fg T)mg);constructor.
 - pose proof(mg _ raw0)as v;rewrite ArithmeticCheckerFacts.model_rename in v;cbn [rename_term]in v;rewrite width_ren in v;exact v.
 - pose proof(mg _ rank0)as v;rewrite ArithmeticRankedRedexProgram.model_rename in v;cbn [rename_term]in v;rewrite width_ren,carrier_ren in v;exact v.
 - pose proof(more _ y0)as v;rewrite ArithmeticCheckerFacts.model_rename in v;cbn [rename_term]in v;rewrite rename_term_comp,ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v;exact v.
 - rewrite rename_term_comp,ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in u0;exact u0.
 - pose proof(more _ by0)as v;cbn [rename_formula]in v;unfold cap in v|-*;cbn [rename_term]in v;rewrite rename_term_comp,ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v;exact v.
 - rewrite rename_term_comp,ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in bu;exact bu.
 - pose proof(mg _ tmp)as v;rewrite ArithmeticRankedRedexProgram.model_rename in v;cbn [rename_term]in v;rewrite ArithmeticRankStampShiftSupply.size_rename,width_ren,carrier_ren in v;exact v.
Qed.
Theorem fresh G p X (go:forall J f R Z Y U T,ext G J f->ArithmeticDevelopedNormalObserver.observer J(ren f p)R Z Y U T->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(raw_table G(W p));intros J f R m _ r0.
 eapply(rank_table J(rn f(carrier p))R(Succ(rn f(W p))));intros K g Z m0 z0.
 eapply(rank_table K(size(rn g(rn f(carrier p)))(rn g(rn f(W p))))(rn g R)(Succ(rn g(rn f(W p)))));intros L h T m1 t0.
 repeat rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fgh:=fun k=>h(g(f k))). pose(gh:=fun k=>h(g k)).
 pose(both:=join _ _ _ _ _ m0 m1). pose(all0:=join _ _ _ _ _ m both).
 eapply(finish L(ren fgh p)(rn gh R)(rn h Z)T).
 - pose proof(both _ r0)as d;rewrite ArithmeticCheckerFacts.model_rename in d;cbn [rename_term]in d;rewrite rename_term_comp,width_ren in d;exact d.
 - pose proof(m1 _ z0)as d;rewrite ArithmeticRankedRedexProgram.model_rename in d;cbn [rename_term]in d;repeat rewrite rename_term_comp in d;rewrite width_ren,carrier_ren in d;exact d.
 - rewrite ArithmeticRankStampShiftSupply.size_rename in t0;cbn [rename_term]in t0;repeat rewrite rename_term_comp in t0;rewrite carrier_ren,width_ren in t0;exact t0.
 - intros J0 v R0 Z0 Y0 U0 T0 more bank;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply(go J0 (fun k=>v(fgh k)) R0 Z0 Y0 U0 T0(join _ _ _ _ _ all0 more)).
   destruct bank;constructor;unfold W,O,carrier,room,ArithmeticFusedOccurrenceCopyOffsetEdge.cap,ArithmeticFusedOccurrenceCopyOffsetEdge.size,ArithmeticFusedOccurrenceCopyOffsetEdge.base,ArithmeticUniformStampObservers.rank_size,ren in *;repeat rewrite rename_term_comp in *;assumption.
Qed.
Definition lift G p R Z Y U T J f(m:ext G J f)(b:ArithmeticDevelopedNormalObserver.observer G p R Z Y U T):
 ArithmeticDevelopedNormalObserver.observer J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T).
Proof.
 destruct b as [raw0 rank0 raw1 offset0 bY bU tmp];constructor.
 - pose proof(m _ raw0)as v;rewrite ArithmeticCheckerFacts.model_rename in v;cbn [rename_term]in v;rewrite width_ren in v;exact v.
 - pose proof(m _ rank0)as v;rewrite ArithmeticRankedRedexProgram.model_rename in v;cbn [rename_term]in v;rewrite carrier_ren,width_ren in v;exact v.
 - pose proof(m _ raw1)as v;rewrite ArithmeticCheckerFacts.model_rename in v;cbn [rename_term]in v;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v;exact v.
 - pose proof(m _ offset0)as v;rewrite ArithmeticOffsetShiftProgram.model_rename in v;cbn [rename_term]in v;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v;exact v.
 - pose proof(m _ bY)as v;cbn [rename_formula]in v;unfold ArithmeticFusedOccurrenceCopyOffsetEdge.cap,cap in *;cbn [rename_term]in v;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v;exact v.
 - pose proof(m _ bU)as v;cbn [rename_formula]in v;unfold ArithmeticFusedOccurrenceCopyOffsetEdge.cap,cap in *;cbn [rename_term]in v;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v;exact v.
 - pose proof(m _ tmp)as v;rewrite ArithmeticRankedRedexProgram.model_rename in v;cbn [rename_term]in v;rewrite ArithmeticRankStampShiftSupply.size_rename,carrier_ren,width_ren in v;exact v.
Defined.
End ArithmeticDevelopedNormalSupply.
Print Assumptions ArithmeticDevelopedNormalSupply.fresh.
