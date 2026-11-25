(** Uniform standard realization of the ambient-tower domain and its
    independent order/cap guards. This produces original PTS terms for
    externally supplied numerical certificates, not a native totality axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith NArith.Nnat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceSourceLiftBinary ResourceSourceLiftBinaryRealization NamedTemplates NamedBeta
 PositiveNormalizationTowerDomain PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerRealization PositiveNormalizationNativeTowerOrder
 PositiveNormalizationTowerSupply PositiveNormalizationNativeTowerSupply.
Import ListNotations.
Module PositiveNormalizationTowerSupplyRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
 ResourceSourceLiftBinary.ResourceSourceLiftBinary
 ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerRealization.PositiveNormalizationNativeTowerRealization
 PositiveNormalizationNativeTowerOrder.PositiveNormalizationNativeTowerOrder
 PositiveNormalizationNativeTowerSupply.PositiveNormalizationNativeTowerSupply.
Definition Rel (f x y:closed_term):=app(app f x)y.
Definition Dom p:=app domain p.
Definition use(f:closed_term)xs:=NamedBeta.NamedBeta.apply_spine f xs.

Ltac native_spine :=
 cbn[numeric_fields supply_fields];
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
  [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
    NamedTemplates.NamedTemplates.names lookup napps fold_left C Num Pos Succ Le Cap Tower D];
   rewrite ?lift_closed_zero;reflexivity|
   rewrite ?lift_closed_zero;assumption|]);
 apply NamedBeta.NamedBeta.named_spine_nil.
Ltac native_result :=
 cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
  napps fold_left Le NLe Cap Tower D Bit Node];rewrite ?lift_closed_zero;reflexivity.

Lemma refl_application x:Typed ε x carrier ->Typed ε(use refl[x])(Rel order x x).
Proof.
 intro H;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=refl_type)(fields:=[(0,C)])(e:=NamedTemplates.NamedTemplates.names [])
 (body:=Le(NVar 0)(NVar 0));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply refl_typed].
Qed.
Lemma step_application x y hs:Typed ε x carrier ->Typed ε y carrier ->
 Typed ε hs(SuccTerm x y) ->Typed ε(use step[x;y;hs])(Rel order x y).
Proof.
 intros Hx Hy Hs;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=step_type)(fields:=[(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))])
 (e:=NamedTemplates.NamedTemplates.names [])(body:=Le(NVar 0)(NVar 1));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply step_typed].
Qed.
Lemma trans_application x y z hxy hyz:
 Typed ε x carrier ->Typed ε y carrier ->Typed ε z carrier ->
 Typed ε hxy(Rel order x y) ->Typed ε hyz(Rel order y z) ->
 Typed ε(use trans[x;y;z;hxy;hyz])(Rel order x z).
Proof.
 intros Hx Hy Hz Hxy Hyz;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=trans_type)(fields:=[(0,C);(1,C);(2,C);(3,Le(NVar 0)(NVar 1));(4,Le(NVar 1)(NVar 2))])
 (e:=NamedTemplates.NamedTemplates.names [])(body:=Le(NVar 0)(NVar 2));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply trans_typed].
Qed.
Lemma numeric_intro_application x y nx ny le:
 Typed ε x carrier ->Typed ε y carrier ->Typed ε nx(NumTerm x) ->Typed ε ny(NumTerm y) ->
 Typed ε le(Rel order x y) ->Typed ε(use numeric_intro[x;y;nx;ny;le])(Rel numeric x y).
Proof.
 intros Hx Hy Hnx Hny Hle;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=numeric_intro_type)(fields:=[(0,C);(1,C)]++numeric_fields(NVar 0)(NVar 1))
 (e:=NamedTemplates.NamedTemplates.names [])(body:=NLe(NVar 0)(NVar 1));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply numeric_intro_typed].
Qed.
Lemma ceiling_positive_application x hx:
 Typed ε x carrier ->Typed ε hx(PosTerm x) ->
 Typed ε(use ceiling_positive[x;hx])(Rel ceiling x(BitTerm false x)).
Proof.
 intros Hx Hhx;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=ceiling_positive_type)(fields:=[(0,C);(1,Pos(NVar 0))])
 (e:=NamedTemplates.NamedTemplates.names [])(body:=Cap(NVar 0)(Bit false(NVar 0)));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply ceiling_positive_typed].
Qed.
Lemma introduction_application p h c b np hc pc ht:
 Typed ε p carrier ->Typed ε h carrier ->Typed ε c carrier ->Typed ε b carrier ->
 Typed ε np(NumTerm p) ->Typed ε hc(Rel ceiling h c) ->
 Typed ε pc(Rel order p c) ->Typed ε ht(Graph tower h b) ->
 Typed ε(use introduction[p;h;c;b;np;hc;pc;ht])(Dom p).
Proof.
 intros Hp Hh Hc Hb Hnp Hhc Hpc Hht;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=introduction_type)(fields:=[(0,C)]++supply_fields(NVar 0))
 (e:=NamedTemplates.NamedTemplates.names [])(body:=D(NVar 0));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply introduction_typed].
Qed.
Lemma restriction_application q p qp dp:
 Typed ε q carrier ->Typed ε p carrier ->Typed ε qp(Rel numeric q p) ->Typed ε dp(Dom p) ->
 Typed ε(use restrict[q;p;qp;dp])(Dom q).
Proof.
 intros Hq Hp Hqp Hdp;unfold use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=restrict_type)(fields:=[(0,C);(1,C);(2,NLe(NVar 0)(NVar 1));(3,D(NVar 1))])
 (e:=NamedTemplates.NamedTemplates.names [])(body:=D(NVar 0));
 [native_spine|apply NamedTemplates.NamedTemplates.close_evaluate|native_result|apply restrict_typed].
Qed.

Fixpoint order_witness p n:closed_term:=match n with
 |0=>use refl[qnat p]
 |S n=>use trans[qnat p;qnat(p+n);qnat(S(p+n));order_witness p n;
   use step[qnat(p+n);qnat(S(p+n));natural_successor_witness(p+n)]]
 end.
Theorem order_witness_typed p n:
 Typed ε(order_witness p n)(Rel order(qnat p)(qnat(p+n))).
Proof.
 induction n as[|n IH];cbn[order_witness].
 - rewrite Nat.add_0_r;apply refl_application,qnat_typed.
 - rewrite Nat.add_succ_r;apply trans_application;auto using qnat_typed.
   apply step_application;auto using qnat_typed,natural_successor_witness_typed.
Qed.
Definition numeric_witness p q:=use numeric_intro[qnat p;qnat q;
 natural_witness p;natural_witness q;order_witness p(q-p)].
Theorem numeric_witness_typed p q:p<=q ->
 Typed ε(numeric_witness p q)(Rel numeric(qnat p)(qnat q)).
Proof.
 intro H;unfold numeric_witness;apply numeric_intro_application;
 auto using qnat_typed,natural_witness_typed.
 pose proof(order_witness_typed p(q-p))as K;replace(p+(q-p))with q in K by lia;exact K.
Qed.

Definition ceiling_witness h:=match N.of_nat h with
 |N0=>ceiling_zero
 |Npos p=>use ceiling_positive[quote(encode_positive p);positive_witness p]
 end.
Theorem ceiling_witness_typed h:
 Typed ε(ceiling_witness h)(Rel ceiling(qnat h)(qnat(2*h+1))).
Proof.
 unfold ceiling_witness,qnat,encode_nat;rewrite Nat2N.inj_add,Nat2N.inj_mul.
 destruct(N.of_nat h)as[|p].
 - exact ceiling_zero_typed.
 - change(Typed ε(use ceiling_positive[quote(encode_positive p);positive_witness p])
   (Rel ceiling(quote(encode_positive p))(BitTerm false(quote(encode_positive p))))).
   apply ceiling_positive_application;auto using quote_typed,positive_witness_typed.
Qed.

Definition supplied_witness p h b:=use introduction[qnat p;qnat h;qnat(2*h+1);qnat b;
 natural_witness p;ceiling_witness h;order_witness p(2*h+1-p);tower_witness h].
Theorem supplied_witness_typed p h b xs:
 PositiveNormalizationTowerSupply.PositiveNormalizationTowerSupply.supplied p h b xs ->
 Typed ε(supplied_witness p h b)(Dom(qnat p)).
Proof.
 intros[HP HT];unfold PositiveNormalizationTowerSupply.PositiveNormalizationTowerSupply.cap in HP.
 unfold supplied_witness;apply introduction_application;
 auto using qnat_typed,natural_witness_typed,ceiling_witness_typed.
 - pose proof(order_witness_typed p(2*h+1-p))as K;replace(p+(2*h+1-p))with(2*h+1)in K by lia;exact K.
 - apply(trace_realization h b xs);exact HT.
Qed.
Definition standard_witness p:=supplied_witness p(p/2)(Bounds.tower(p/2)2).
Theorem standard_witness_typed p:Typed ε(standard_witness p)(Dom(qnat p)).
Proof.
 unfold standard_witness.
 destruct(PositiveNormalizationTowerDomain.PositiveNormalizationTowerDomain.standard_trace(p/2))
 as[b[xs HT]].
 pose proof(PositiveNormalizationTowerDomain.PositiveNormalizationTowerDomain.trace_value(p/2)b xs HT)as E.
 subst b;apply(supplied_witness_typed p(p/2)(Bounds.tower(p/2)2)xs),
 PositiveNormalizationTowerSupply.PositiveNormalizationTowerSupply.exact_supply;exact HT.
Qed.
End PositiveNormalizationTowerSupplyRealization.
Print Assumptions PositiveNormalizationTowerSupplyRealization.restriction_application.
Print Assumptions PositiveNormalizationTowerSupplyRealization.order_witness_typed.
Print Assumptions PositiveNormalizationTowerSupplyRealization.numeric_witness_typed.
Print Assumptions PositiveNormalizationTowerSupplyRealization.ceiling_witness_typed.
Print Assumptions PositiveNormalizationTowerSupplyRealization.supplied_witness_typed.
Print Assumptions PositiveNormalizationTowerSupplyRealization.standard_witness_typed.
