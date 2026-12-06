(** Compare the actual bounded predicate formula on named finite ordinals,
    with arbitrary answer for falsity. Bounded universal quantification
    collects only the finitely many names below the supplied endpoint. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics
 HSetoidSemantics FullNATInterpretation HFiniteMarginSemantics HFullNatGraphs
 RelationalInterpretation HInterpretation.
From FiniteArithmetic Require Quantifiers GraphTable Boundary.
From Pi1Reflection Require Predicate.
From Pi1Limits Require ZeroMarginArithmetic ZeroMarginNames ZeroMarginLaws
 RelativeR RelativeRecovery RelativeHLogic RelativeDomain RelativeMatrix
 RelativeCardOrdinals RelativeSumMargin.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Section Matrix.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variable s:ZeroMarginLaws.certificate.
Local Abbreviation r:=(RelativeRecovery.interpret B M).
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation num:=(RelativeSumMargin.numeral B M).
Local Abbreviation next:=(RelativeCardOrdinals.successor B M).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation ext:=(hs_extend M).
Lemma successor i x y (nx:num i x): next x y <-> num(S i)y.
Proof.
 rewrite RelativeSumMargin.digit. split;[intro xy;apply RelativeR.unit;now exists x|].
 intro h. pose(v:=ext x(fun _=>y)). apply(proj1(RelativeCardOrdinals.succ_read B M (Var 0)(Var 1)v)).
 apply RelativeHLogic.stable;intro deny;apply h;intros[a [na ay]].
 pose(u:=ext a(fun _=>y)). assert(same:forall t,E(u t)(v t)).
 { intros[|t];[exact(RelativeSumMargin.unique B M hm i a x na nx)|apply RelativeHLogic.refl,hm]. }
 apply deny,(proj1(RelativeDomain.proper B M hm _ u v same)).
 exact(proj2(RelativeCardOrdinals.succ_read B M (Var 0)(Var 1)u)ay).
Qed.
Definition agrees p:=forall rho v,(forall i,num(N.to_nat(v i))(rho i))->
 (r rho(full_nat_translation 0 p)<->J(predicate_arithmetic_denote v p)).
Lemma graphs o i j l:agrees(GraphTable.field o i j l).
Proof.
 intros rho v names. destruct o;
 unfold GraphTable.field,full_nat_translation;cbn [translate];
 unfold instantiate3,instantiate2;rewrite RelativeHLogic.substitution.
 - transitivity(RelativeSumMargin.addition B M (rho i)(rho j)(rho l)).
   + apply(RelativeHLogic.ext B M _ 3 h_full_nat_add_template_scoped);intros[|[|[|t]]] lt;try reflexivity;lia.
   + rewrite (ZeroMarginArithmetic.add B M hm s _ _ _ _ _ (names i)(names j)),
       (ZeroMarginArithmetic.value B M hm _ _ _ (names l)).
     apply RelativeR.congr;cbn [predicate_arithmetic_denote term_denote];lia.
 - transitivity(ZeroMarginLaws.product B M (rho i)(rho j)(rho l)).
   + apply(RelativeHLogic.ext B M _ 3 h_full_nat_mul_template_scoped);intros[|[|[|t]]] lt;try reflexivity;lia.
   + rewrite (ZeroMarginArithmetic.mul B M hm s _ _ _ _ _ (names i)(names j)),
       (ZeroMarginArithmetic.value B M hm _ _ _ (names l)).
     apply RelativeR.congr;cbn [predicate_arithmetic_denote term_denote];rewrite <-N2Nat.inj_mul;lia.
 - transitivity(ZeroMarginLaws.power B M (rho i)(rho l)).
   + apply(RelativeHLogic.ext B M _ 2 h_full_nat_exp_template_scoped);intros[|[|t]] lt;try reflexivity;lia.
   + rewrite (ZeroMarginArithmetic.exp B M hm s _ _ _ (names i)),
       (ZeroMarginArithmetic.value B M hm _ _ _ (names l)).
     apply RelativeR.congr;change(2^N.to_nat(v i)=N.to_nat(v l)<->(2^v i=v l)%N).
     change (N.to_nat 2 ^ N.to_nat(v i)=N.to_nat(v l)<->(2^v i=v l)%N);rewrite <-N2Nat.inj_pow;lia.
Qed.
Lemma collect (P:nat->Prop)n:
 (forall i,i<=n->J(P i))->J(forall i,i<=n->P i).
Proof.
 induction n as[|n ih];intros f deny.
 - apply(f 0 ltac:(lia));intro h;apply deny;intros i le;replace i with 0 by lia;exact h.
 - apply(ih(fun i le=>f i ltac:(lia)));intro rest;apply(f(S n)ltac:(lia));intro last.
   apply deny;intros i le;destruct(Nat.eq_dec i(S n))as[->|ne];[exact last|apply rest;lia].
Qed.
Lemma test p (bd:bounded p) v:{predicate_arithmetic_denote v p}+{~predicate_arithmetic_denote v p}.
Proof.
 destruct(Predicate.characteristic p v)eqn:bit;[left;now apply(Predicate.correct p bd)|right;intro h;apply(Predicate.correct p bd v)in h;congruence].
Qed.
Lemma is_bounded p (f:Quantifiers.fragment Boundary.graphs p):bounded p.
Proof. induction f;try constructor;auto. destruct H as[o[i[j[l ->]]]];destruct o;constructor. Qed.
Lemma fragment p (shape:Quantifiers.fragment Boundary.graphs p):agrees p.
Proof.
 induction shape;intros rho v named.
 - change(E(rho i)(rho j)<->J(v i=v j)). split.
   + intros eq deny;destruct(N.eq_dec(v i)(v j))as[same|ne];[auto|].
     exact(ZeroMarginNames.conflict B M hm (N.to_nat(v i))(N.to_nat(v j)) _ _ ltac:(intro h;apply ne;lia)(named i)(named j)eq).
   + intros seen;apply RelativeHLogic.stable with (p:=Eq(Var i)(Var j))(v:=rho).
     intro deny;apply seen;intro eq;apply deny.
     apply(RelativeSumMargin.unique B M hm (N.to_nat(v i)));[apply named|rewrite eq;apply named].
 - change(num 0(rho i)<->J(v i=0%N)). rewrite(ZeroMarginArithmetic.value B M hm _ _ _ (named i)).
   apply RelativeR.congr;lia.
 - rewrite RelativeMatrix.order. rewrite(ZeroMarginNames.below B M hm _ _ _ _ (named i)(named j)).
   apply RelativeR.congr;change(N.to_nat(v i)<=N.to_nat(v j)<->(v i<=v j)%N);lia.
 - rewrite (RelativeCardOrdinals.succ_read B M (Var i)(Var j)rho).
   rewrite(successor _ _ _ (named i)),(ZeroMarginArithmetic.value B M hm _ _ _ (named j)).
   apply RelativeR.congr;cbn [predicate_arithmetic_denote term_denote];lia.
 - change((r rho(full_nat_translation 0 p)->B)<->J(~predicate_arithmetic_denote v p)).
   rewrite(IHshape rho v named). destruct(test p (is_bounded _ shape)v);unfold RelativeR.J;tauto.
 - change((r rho(full_nat_translation 0 p)->r rho(full_nat_translation 0 q))<->
       J(predicate_arithmetic_denote v p->predicate_arithmetic_denote v q)).
   rewrite(IHshape1 rho v named),(IHshape2 rho v named).
   destruct(test p (is_bounded _ shape1)v);unfold RelativeR.J;tauto.
 - set(env:=fun x=>ext x rho).
   change((forall x,r(env x)(h_nat_minus_template 0)->
     r(env x)(full_nat_translation 0(Rel2 0(Var 0)(Var(S j))))->
     r(env x)(full_nat_translation 0 p)) <->
     J(forall t,(t<=v j)%N ->predicate_arithmetic_denote(extend_valuation t v)p)).
   assert(body:forall t x,num(N.to_nat t)x->
      (r(env x)(full_nat_translation 0 p)<->J(predicate_arithmetic_denote(extend_valuation t v)p))).
   { intros t x nx;apply IHshape;intros[|i];[exact nx|apply named]. }
   split.
   + intros h deny.
     apply(collect(fun i=>predicate_arithmetic_denote(extend_valuation(N.of_nat i)v)p)(N.to_nat(v j))).
     * intros i le denied;apply(ZeroMarginArithmetic.prefix B M _ i _ le(named j));intros[x nx].
       apply(proj1(body(N.of_nat i)x ltac:(now rewrite Nat2N.id)));[apply(h x)|exact denied].
       -- apply RelativeDomain.at_margin;split;[exact(RelativeSumMargin.numeral_natural B M hm i x nx)|apply RelativeHLogic.refl,hm].
       -- apply RelativeMatrix.order;apply(ZeroMarginNames.below B M hm _ _ _ _ nx(named j)),RelativeR.unit,le.
     * intro all;apply deny;intros t le;rewrite <-(N2Nat.id t);apply all;lia.
   + intros h x _ hx;apply RelativeHLogic.stable;intro deny.
     apply(proj1(RelativeMatrix.order B M 0 _ _ _)hx);intros[mem|eq].
     * apply(ZeroMarginNames.member B M hm _ x _ (named j)mem);intros[i [lt nx]].
       apply h;intro all;apply deny,(proj2(body(N.of_nat i)x ltac:(now rewrite Nat2N.id))),RelativeR.unit,all;lia.
     * pose proof(ZeroMarginNames.proper B M hm _ _ _ (RelativeHLogic.sym B M hm _ _ eq)(named j)) as name.
       apply h;intro all;apply deny,(proj2(body(v j)x name)),RelativeR.unit,all;lia.
 - destruct H as[o[i[j[l ->]]]];apply graphs,named.
Qed.
Theorem bounded_matrix p (bd:bounded p)(wf:formula_wf TPred p=true):agrees p.
Proof. exact(fragment p (Boundary.full p bd wf)). Qed.
End Matrix.
Print Assumptions bounded_matrix.
