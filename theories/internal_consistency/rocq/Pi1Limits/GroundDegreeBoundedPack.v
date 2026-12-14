(** Dependent introduction and elimination of Good's invariant with the
    two actual continuation arguments. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalBounded
 DirectRFunctionalAddition DirectRFunctionalCases.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeSplit
 GroundDegreeBoundedBranches GroundDegreeBoundedList GroundDegreeBoundedEnumeration.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic.
Unset Implicit Arguments.
Definition fresh h t:=forall k(env:nat->Term nat k),scoped(under h env)t=shift(scoped env t).
Lemma free_name h i:i<>h->fresh h(name i).
Proof. intros ne k env;exact(after env h i ne). Qed.
Lemma free_closed h t:fresh h(closed t).
Proof. intros k env;apply lift_closed_shift. Qed.
Lemma free_call h a b:fresh h a->fresh h b->fresh h(call a b).
Proof. intros f g k env;cbn [scoped];rewrite f,g;reflexivity. Qed.
Ltac free := first [apply free_closed|apply free_name;lia|apply free_call;free].
Definition cont {k} n(x z:Term nat k):=Arrow(GAt x)(Arrow(CaseAt n x)z).
Lemma move_cont {k} n(x z:Term nat k):shift(cont n x z)=cont n(shift x)(shift z).
Proof. unfold cont;rewrite !shift_arrow,FunctionalBounded.shift_observed, FunctionalBounded.shift_case;reflexivity. Qed.
Definition wrap n y body :=lambda 6(closed(𝓤 8))
 (lambda 7(arrow(seen y)(arrow(flat(choices n y))(name 6)))body).
Definition pipes {k}(G:Ctx nat k)env n y:=Typed G(env 6)(𝓤 8) /\
 Typed G(env 7)(cont n(scoped env y)(env 6)).
Lemma move_pipes {k}(G:Ctx nat k) env n y h A:
 fresh h y->6<>h->7<>h->pipes G env n y->pipes(G & A)(under h env)n y.
Proof.
 intros sy a b [u v];unfold pipes;rewrite !after by lia;rewrite sy,<-move_cont.
 exact(conj(weakening RankSorts _ _ A u)(weakening RankSorts _ _ A v)).
Qed.

Lemma wrap_typed {k}(G:Ctx nat k)env n y body:
 fresh 6 y->fresh 7 y->Typed G(scoped env y)(lift_closed Domain)->
 (let x:=scoped env y in let K:=cont n(shift x)V0 in let J:=G & 𝓤 8 & K in
 let eta:=under 7(under 6 env) in pipes J eta n y->Typed J(scoped eta body)(eta 6))->
 Typed G(scoped env(wrap n y body))(InvariantAt n(scoped env y)).
Proof.
 intros sy ty obj use.
 set(x:=scoped env y);set(K:=cont n(shift x)V0).
 change(Typed G(lam(𝓤 8)(lam(scoped(under 6 env)(arrow(seen y)(arrow(flat(choices n y))(name 6))))
 (scoped(under 7(under 6 env))body)))(InvariantAt n x)).
 assert(slot:scoped(under 6 env)(arrow(seen y)(arrow(flat(choices n y))(name 6)))=K).
 { cbn [scoped];rewrite scope_flat,mapped_cases;unfold K,cont,x,seen,invoke;cbn [spine fold_left scoped];rewrite sy;reflexivity. }
 rewrite slot;apply(tLam(tU G 8)).
 assert(xtype:Typed(G & 𝓤 8)(shift x)(lift_closed Domain))by(rewrite lift_closed_shift;exact(weakening RankSorts _ _ _ obj)).
 assert(Kty:Typed(G & 𝓤 8)K(𝓤 9)).
 { apply(arrow_formation _ _ _ 6 9);[apply FunctionalBounded.observed_formation,xtype|].
   apply(arrow_formation _ _ _ 8 8);[apply FunctionalBounded.case_formation,xtype|exact(tV _ fzero)]. }
 change (Typed(G & 𝓤 8)(lam K(scoped(under 7(under 6 env))body))(Arrow
 (Arrow(shift(GAt x))(Arrow(shift(CaseAt n x))V0))V0)).
 rewrite FunctionalBounded.shift_observed,FunctionalBounded.shift_case.
 apply(tLam Kty);apply use.
 split;[exact(weakening RankSorts _ _ K(tV(G & 𝓤 8)fzero))|].
 change(Typed(G & 𝓤 8 & K)V0(cont n(scoped(under 7(under 6 env))y)(shift V0))).
 rewrite ty,sy,<-move_cont;exact(tV _ fzero).
Qed.

Lemma receive_typed {k}(G:Ctx nat k)env n x inv z g c body:
 fresh g x->Typed G(scoped env x)(lift_closed Domain)->Typed G(scoped env inv)(InvariantAt n(scoped env x))->
 Typed G(scoped env z)(𝓤 8)->
 (let X:=scoped env x in let A:=GAt X in let B:=CaseAt n(shift X) in
 Typed(G & A & B)(scoped(under c(under g env))body)(shift(shift(scoped env z))))->
 Typed G(scoped env(receive_inv n x inv z g c body))(scoped env z).
Proof.
 intros unchanged tx hi hz leaf;set(X:=scoped env x) in *.
 pose proof(tApp hi hz)as selected.
 change(Typed G(app(scoped env inv)(scoped env z))
 (subst(Arrow(Arrow(shift(GAt X))(Arrow(shift(CaseAt n X))V0))V0)(scoped env z)))in selected.
 rewrite !subst_arrow,!substitute_shift,!subst_V0 in selected.
 apply(arrow_application _ _ _ _ _ selected).
 change(Typed G(lam(GAt X)(lam(scoped(under g env)(flat(choices n x)))
 (scoped(under c(under g env))body)))(cont n X(scoped env z))).
 rewrite scope_flat,mapped_cases,unchanged;apply(tLam(FunctionalBounded.observed_formation _ _ tx)).
 rewrite shift_arrow,FunctionalBounded.shift_case.
 apply(tLam (FunctionalBounded.case_formation (G & GAt X) n (shift X) ltac:(rewrite lift_closed_shift;exact(weakening RankSorts _ _ _ tx)))).
 exact leaf.
Qed.
Lemma received {k}(G:Ctx nat k)(env:nat->Term nat k)n x g c:
 x<>g->x<>c->g<>c->Typed G(env x)(lift_closed Domain)->
 let A:=GAt(env x) in let B:=CaseAt n(shift(env x)) in
 data_at(G & A & B)(under c(under g env))n x g c.
Proof.
 intros xg xc gc tx A B;split;[split|].
 - change(Typed(G & A & B)(under c(under g env)x)(lift_closed Domain)).
   rewrite !after by lia;rewrite !lift_closed_shift;exact(weakening RankSorts _ _ B(weakening RankSorts _ _ A tx)).
 - change(Typed(G & A & B)(under c(under g env)g)(GAt(under c(under g env)x))).
   rewrite(after _ c g gc),(after _ c x xc),(after env g x xg),<-!FunctionalBounded.shift_observed.
   unfold under;rewrite Nat.eqb_refl;exact(weakening RankSorts _ _ B(tV(G & A)fzero)).
 - rewrite(after _ c x xc),(after env g x xg),<-FunctionalBounded.shift_case;unfold under;rewrite Nat.eqb_refl;exact(tV _ fzero).
Qed.
Lemma deliver {k}(G:Ctx nat k)env n x cs:known G env x->pipes G env n(term_of x)->
 Typed G(scoped env cs)(CaseAt n(scoped env(term_of x)))->
 Typed G(scoped env(spine [observed x;cs](name 7)))(env 6).
Proof. intros [tx hx][tz krow]hc;exact(arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _ krow hx)hc). Qed.
Print Assumptions wrap_typed.
Print Assumptions receive_typed.
