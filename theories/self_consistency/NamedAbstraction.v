(** Structural typing of evaluated named telescopes. These lemmas assemble
    ORIGINAL lambda/Pi/application rules from already checked dependencies;
    they neither change the typing judgment nor assume a checker result. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import NamedTemplates NamedBeta.
Import ListNotations.
Module NamedAbstraction.
Import CommonCodes Core Structural.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Definition HasType {n}(G:Ctx nat n)(e:NT.environment n)(t T:named):Prop :=
 exists u A,NT.evaluate t e=Some u /\ NT.evaluate T e=Some A /\ Typed G u A.
Lemma has_closed n(G:Ctx nat n)e t A : Typed ε t A -> HasType G e(NClosed t)(NClosed A).
Proof. intro H;exists(lift_closed t),(lift_closed A);repeat split;try reflexivity;apply lift_closed_typed,H. Qed.
Lemma has_sort n(G:Ctx nat n)e r : HasType G e(NSort r)(NSort 0).
Proof. exists(𝓤 r),(𝓤 0);repeat split;try reflexivity;apply tU. Qed.


Lemma has_pi n(G:Ctx nat n)e x A B U a b :
 NT.evaluate A e=Some U -> Typed G U(𝓤 a) ->
 HasType(G & U)(NT.extend x e)B(NSort b) ->
 HasType G e(NPi x A B)(NSort(Nat.max(S a)b)).
Proof.
 intros HA HU [V[W[HV[HW HT]]]];cbn[NT.evaluate]in HW;injection HW as <-.
 exists(Π U V),(𝓤(Nat.max(S a)b));cbn[NT.evaluate];rewrite HA,HV;
 repeat split;try reflexivity;exact(tPi HU HT).
Qed.
Lemma has_arrow n(G:Ctx nat n)e A B a b :
 HasType G e A(NSort a) -> HasType G e B(NSort b) ->
 HasType G e(nArrow A B)(NSort(Nat.max(S a)b)).
Proof.
 intros[U[V[HU[HV HT]]]][W[X[HW[HX HS]]]].
 cbn[NT.evaluate]in HV,HX;injection HV as <-;injection HX as <-.
 exists(Arrow U W),(𝓤(Nat.max(S a)b));cbn[nArrow NT.evaluate];rewrite HU,HW;
 repeat split;try reflexivity;apply tPi;[exact HT|exact(weakening RankSorts W(𝓤 b)U HS)].
Qed.
Lemma has_lambda n(G:Ctx nat n)e x A t T U a :
 NT.evaluate A e=Some U -> Typed G U(𝓤 a) ->
 HasType(G & U)(NT.extend x e)t T -> HasType G e(NLam x A t)(NPi x A T).
Proof.
 intros HA HU [v[V[Hv[HV HT]]]].
 exists(lam U v),(Π U V);cbn[NT.evaluate];rewrite HA,Hv,HV;
 repeat split;try reflexivity;exact(tLam HU HT).
Qed.
Lemma has_arrow_application n(G:Ctx nat n)e f u A B :
 HasType G e f(nArrow A B) -> HasType G e u A -> HasType G e(NApp f u)B.
Proof.
 intros[v[V[Hv[HV HT]]]][w[W[Hw[HW HS]]]].
 cbn[nArrow NT.evaluate]in HV;rewrite HW in HV.
 destruct(NT.evaluate B e)as[T|]eqn:ET;[|discriminate HV].
 injection HV as <-.
 exists(app v w),T;cbn[NT.evaluate];rewrite Hv,Hw;repeat split;try reflexivity;
 [exact ET|eapply arrow_application;eassumption].
Qed.
Lemma has_variable n(G:Ctx nat n)e x T(i:Fin n) :
 e x=Some(var i) -> NT.evaluate T e=Some(G !! i) -> HasType G e(NVar x)T.
Proof. intros Hx HT;exists(var i),(G !! i);repeat split;try assumption;apply tV. Qed.

Inductive Lambdas : forall n,Ctx nat n -> NT.environment n -> list(nat*named) -> named -> named -> Prop :=
| lambdas_nil n G e t T : HasType G e t T -> Lambdas n G e [] t T
| lambdas_cons n G e x A fields t T U a :
 NT.evaluate A e=Some U -> Typed G U(𝓤 a) ->
 Lambdas(S n)(G & U)(NT.extend x e)fields t T ->
 Lambdas n G e((x,A)::fields)t T.
Arguments Lambdas {n} G e fields t T.
Arguments lambdas_nil {n G e t T} _.
Arguments lambdas_cons {n G e x A fields t T U a} _ _ _.
Theorem lambdas_typed n(G:Ctx nat n)e fields t T :
 Lambdas G e fields t T -> HasType G e(nlams fields t)(npis fields T).
Proof.
 intro H;induction H as[n G e t T H|n G e x A fields t T U a HA HU H IH].
 - exact H.
 - destruct IH as[u[B[Hu[HB Htyped]]]].
   exists(lam U u),(Π U B);cbn[nlams npis fold_right NT.evaluate fst snd].
   unfold nlams in Hu;unfold npis in HB;rewrite HA,Hu,HB;repeat split;try reflexivity;exact(tLam HU Htyped).
Qed.
Theorem closed_lambdas_typed fields t T ht hT :
 Lambdas ε (NT.names [])fields t T ->
 Typed ε(close(nlams fields t)ht)(close(npis fields T)hT).
Proof.
 intro H;destruct(lambdas_typed _ _ _ _ _ _ H)as[u[A[Hu[HA HT]]]].
 pose proof(eq_trans(eq_sym Hu)(NT.close_evaluate _ ht))as Eu;injection Eu as ->.
 pose proof(eq_trans(eq_sym HA)(NT.close_evaluate _ hT))as EA;injection EA as ->;exact HT.
Qed.

Inductive Products : forall n,Ctx nat n -> NT.environment n -> list(nat*named) -> named -> nat -> Prop :=
| products_nil n G e T U b : NT.evaluate T e=Some U -> Typed G U(𝓤 b) -> Products n G e [] T b
| products_cons n G e x A fields T U a b :
 NT.evaluate A e=Some U -> Typed G U(𝓤 a) ->
 Products(S n)(G & U)(NT.extend x e)fields T b ->
 Products n G e((x,A)::fields)T(Nat.max(S a)b).
Arguments Products {n} G e fields T r.
Arguments products_nil {n G e T U b} _ _.
Arguments products_cons {n G e x A fields T U a b} _ _ _.
Theorem products_typed n(G:Ctx nat n)e fields T r :
 Products G e fields T r -> HasType G e(npis fields T)(NSort r).
Proof.
 intro H;induction H as[n G e T U b HT HU|n G e x A fields T U a b HA HU H IH].
 - exists U,(𝓤 b);repeat split;try reflexivity;assumption.
 - destruct IH as[B[V[HB[HV Htyped]]]];cbn[NT.evaluate]in HV;injection HV as <-.
   exists(Π U B),(𝓤(Nat.max(S a)b));cbn[npis fold_right NT.evaluate fst snd].
   unfold npis in HB;rewrite HA,HB;repeat split;try reflexivity;exact(tPi HU Htyped).
Qed.
Theorem closed_products_typed fields T r hT :
 Products ε(NT.names [])fields T r -> Typed ε(close(npis fields T)hT)(𝓤 r).
Proof.
 intro H;destruct(products_typed _ _ _ _ _ _ H)as[u[A[Hu[HA HT]]]].
 pose proof(eq_trans(eq_sym Hu)(NT.close_evaluate _ hT))as Eu;injection Eu as ->.
 cbn[NT.evaluate]in HA;injection HA as <-;exact HT.
Qed.


(** Sorting can be recovered from the already proved product typing. The
    body tree stores no domain-sorting assumptions; original Pi inversion
    supplies each one, including beneath arbitrary conversion derivations. *)
Inductive LambdaBody : forall n,Ctx nat n -> NT.environment n -> list(nat*named) -> named -> named -> Prop :=
| body_nil n G e t T : HasType G e t T -> LambdaBody n G e [] t T
| body_cons n G e x A fields t T U : NT.evaluate A e=Some U ->
 LambdaBody(S n)(G & U)(NT.extend x e)fields t T ->
 LambdaBody n G e((x,A)::fields)t T.
Arguments LambdaBody {n} G e fields t T.
Arguments body_nil {n G e t T} _.
Arguments body_cons {n G e x A fields t T U} _ _.
Theorem lambdas_from_sorted n(G:Ctx nat n)e fields t T :
 LambdaBody G e fields t T -> forall r,
 HasType G e(npis fields T)(NSort r) -> Lambdas G e fields t T.
Proof.
 intro H;induction H as[n G e t T HT|n G e x A fields t T U HA H IH];intros r HP.
 - apply lambdas_nil,HT.
 - destruct HP as[P[V[EP[EV HT]]]].
   cbn[npis fold_right NT.evaluate fst snd]in EP;rewrite HA in EP.
   destruct(NT.evaluate(npis fields T)(NT.extend x e))as[B|]eqn:EB.
   + unfold npis in EB;rewrite EB in EP;injection EP as <-.
     destruct(Π_inversion RankSorts U V B HT)as[a[b[c[Hr[HU[HB HC]]]]]].
     eapply lambdas_cons;[exact HA|exact HU|].
     apply(IH b);exists B,(𝓤 b);repeat split;try reflexivity;assumption.
   + unfold npis in EB;rewrite EB in EP;discriminate EP.
Qed.
Theorem closed_lambda_body_typed fields t T ht hT r :
 LambdaBody ε(NT.names [])fields t T ->
 Typed ε(close(npis fields T)hT)(𝓤 r) ->
 Typed ε(close(nlams fields t)ht)(close(npis fields T)hT).
Proof.
 intros HB HT;apply closed_lambdas_typed;eapply lambdas_from_sorted;[exact HB|].
 exists(close(npis fields T)hT),(𝓤 r);repeat split;try reflexivity;
 [apply NT.close_evaluate|exact HT].
Qed.


(** The checked terminal body may consume the actual upstream well-formed
    context. Its certificate is built from Pi inversion, never rechecked. *)
Inductive LambdaBodyWF : forall n,Ctx nat n -> NT.environment n -> list(nat*named) -> named -> named -> Prop :=
| body_wf_nil n G e t T : (@wf nat RankSorts n G -> HasType G e t T) -> LambdaBodyWF n G e [] t T
| body_wf_cons n G e x A fields t T U : NT.evaluate A e=Some U ->
 LambdaBodyWF(S n)(G & U)(NT.extend x e)fields t T ->
 LambdaBodyWF n G e((x,A)::fields)t T.
Arguments LambdaBodyWF {n} G e fields t T.
Arguments body_wf_nil {n G e t T} _.
Arguments body_wf_cons {n G e x A fields t T U} _ _.
Theorem lambdas_from_sorted_wf n(G:Ctx nat n)e fields t T :
 LambdaBodyWF G e fields t T -> forall r,
 @wf nat RankSorts n G -> HasType G e(npis fields T)(NSort r) -> Lambdas G e fields t T.
Proof.
 intro H;induction H as[n G e t T HT|n G e x A fields t T U HA H IH];intros r WG HP.
 - apply lambdas_nil,HT,WG.
 - destruct HP as[P[V[EP[EV HT]]]].
   cbn[npis fold_right NT.evaluate fst snd]in EP;rewrite HA in EP.
   destruct(NT.evaluate(npis fields T)(NT.extend x e))as[B|]eqn:EB.
   + unfold npis in EB;rewrite EB in EP;injection EP as <-.
     destruct(Π_inversion RankSorts U V B HT)as[a[b[c[Hr[HU[HB HC]]]]]].
     eapply lambdas_cons;[exact HA|exact HU|].
     apply(IH b);[exact(wf_cons a WG HU)|].
     exists B,(𝓤 b);repeat split;try reflexivity;assumption.
   + unfold npis in EB;rewrite EB in EP;discriminate EP.
Qed.
Theorem closed_lambda_body_wf_typed fields t T ht hT r :
 LambdaBodyWF ε(NT.names [])fields t T ->
 Typed ε(close(npis fields T)hT)(𝓤 r) ->
 Typed ε(close(nlams fields t)ht)(close(npis fields T)hT).
Proof.
 intros HB HT;apply closed_lambdas_typed;eapply lambdas_from_sorted_wf;[exact HB|constructor|].
 exists(close(npis fields T)hT),(𝓤 r);repeat split;try reflexivity;
 [apply NT.close_evaluate|exact HT].
Qed.

Lemma evaluate_napps n(e:NT.environment n)xs args :
 Forall2(fun x a=>NT.evaluate x e=Some a)xs args ->
 forall f u,NT.evaluate f e=Some u ->
 NT.evaluate(napps f xs)e=Some(NB.apply_spine u args).
Proof.
 intro H;induction H;intros f u Hf;cbn[napps NB.apply_spine fold_left].
 - exact Hf.
 - apply IHForall2;cbn[NT.evaluate];rewrite Hf,H;reflexivity.
Qed.
Theorem closed_named_spine n(G:Ctx nat n)e xs args fields body final f hF T R :
 Typed ε f(close(npis fields body)hF) ->
 Forall2(fun x a=>NT.evaluate x e=Some a)xs args ->
 NB.NamedSpine G fields (fun _=>None)args final ->
 NT.evaluate body final=Some R -> NT.evaluate T e=Some R ->
 HasType G e(napps(NClosed f)xs)T.
Proof.
 intros Hf Hxs Hsp HR HT.
 exists(NB.apply_spine(lift_closed f)args),R;split.
 - apply evaluate_napps;[exact Hxs|reflexivity].
 - split;[exact HT|].
   eapply NB.named_spine_application;[exact Hsp|apply NT.evaluate_close|exact HR|].
   apply lift_closed_typed,Hf.
Qed.

Lemma application_left_steps n(f g u:Term nat n) : RTC(step nat n) f g -> RTC(step nat n)(app f u)(app g u).
Proof. intro H;induction H;[reflexivity|eapply rtc_step;[apply step_app_left;exact H|exact IHRTC]]. Qed.
Theorem named_application_step n(e:NT.environment n)x domain body f u result :
 NT.evaluate(NLam x domain body)e=Some f ->
 NT.evaluate body(NT.update e x u)=Some result -> app f u →ᵝ result.
Proof.
 cbn[NT.evaluate];destruct(NT.evaluate domain e)as[a|]eqn:Ha;
 destruct(NT.evaluate body(NT.extend x e))as[b|]eqn:Hb;try discriminate.
 intros Hf Hr;injection Hf as <-.
 rewrite NB.evaluate_substitution,Hb in Hr;cbn[option_map]in Hr;injection Hr as <-;apply step_beta.
Qed.
Theorem named_application_steps n(e:NT.environment n)x domain body f u result :
 NT.evaluate(NLam x domain body)e=Some f ->
 NT.evaluate body(NT.update e x u)=Some result -> RTC(step nat n)(app f u)result.
Proof. intros Hf Hr;apply rtc_in;eapply named_application_step;eassumption. Qed.
Lemma named_application_result_steps n(e:NT.environment n)x domain body f u :
 NT.evaluate(NLam x domain body)e=Some f ->
 exists result,NT.evaluate body(NT.update e x u)=Some result /\ RTC(step nat n)(app f u)result.
Proof.
 intro H;destruct(NB.named_application_result e x domain body f u H)as[r[Er Hr]].
 exists r;split;[exact Er|eapply named_application_steps;eassumption].
Qed.
Theorem named_application4_steps n(e:NT.environment n)
 x0 a0 x1 a1 x2 a2 x3 a3 body f u0 u1 u2 u3 result :
 NT.evaluate(NLam x0 a0(NLam x1 a1(NLam x2 a2(NLam x3 a3 body))))e=Some f ->
 NT.evaluate body(NT.update(NT.update(NT.update(NT.update e x0 u0)x1 u1)x2 u2)x3 u3)=Some result ->
 RTC(step nat n)(app(app(app(app f u0)u1)u2)u3)result.
Proof.
 intros H Hr.
 destruct(named_application_result_steps _ e x0 a0 _ f u0 H)as[f1[E1 B1]].
 destruct(named_application_result_steps _ _ x1 a1 _ f1 u1 E1)as[f2[E2 B2]].
 destruct(named_application_result_steps _ _ x2 a2 _ f2 u2 E2)as[f3[E3 B3]].
 pose proof(named_application_steps _ _ x3 a3 body f3 u3 result E3 Hr)as B4.
 transitivity(app(app(app f1 u1)u2)u3).
 - apply application_left_steps,application_left_steps,application_left_steps,B1.
 - transitivity(app(app f2 u2)u3).
   + apply application_left_steps,application_left_steps,B2.
   + transitivity(app f3 u3);[apply application_left_steps,B3|exact B4].
Qed.

End NamedAbstraction.
Print Assumptions NamedAbstraction.closed_lambdas_typed.
Print Assumptions NamedAbstraction.closed_products_typed.
Print Assumptions NamedAbstraction.closed_named_spine.

Print Assumptions NamedAbstraction.closed_lambda_body_typed.

Print Assumptions NamedAbstraction.closed_lambda_body_wf_typed.

Print Assumptions NamedAbstraction.named_application4_steps.
