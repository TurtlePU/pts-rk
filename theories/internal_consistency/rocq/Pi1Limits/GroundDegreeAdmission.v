(** The output motive of admission lives at level three. A branch returns
    the existing argument for the computed finite value of the operation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive
 DirectRFiniteTables DirectRFiniteObservations DirectRFiniteLawElimination DirectRRelationTables DirectRFiniteCertificates.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationLaws
 GroundDegreeObservationSize GroundDegreePointTyping GroundDegreeMotive GroundDegreeSelector GroundDegreeSplit GroundDegreeHorn.
Import ListNotations Codes Core Structural NegativeLogic Positive FiniteTables
 FiniteObservations FiniteLawElimination.
Unset Implicit Arguments.

Definition want q op vs:=call(name 14)(interpret q op vs).
Definition out {k}(rho:nat->Term nat k) q op pre tail:=scoped rho(want q op(args q pre tail)).
Definition motive q op pre todo:=lambda 8(carrier q)(padded(want q op(args q pre(name 8::map name todo)))).
Definition function_at {k}(G:Ctx nat k) q rho :=Typed G(rho 14)(Arrow(selector_type q)(𝓤 3)).
Definition provides {k}(G:Ctx nat k) q rho js := forall j,In j js ->
 Typed G(rho(16+j))(app(rho 14)(lift_closed(point q j))).
Lemma function_next {k}(G:Ctx nat k) q rho B id :
 id<>14->function_at G q rho->function_at(G & B)q(under id rho).
Proof. intros apart have;unfold function_at,under in *.
 assert(eq:(14=?id)=false) by(apply Nat.eqb_neq;lia);rewrite eq.
 pose proof(weakening RankSorts _ _ B have) as t;unfold shift in t;now rewrite rename_arrow,rename_selector_type in t. Qed.
Lemma provide_next {k}(G:Ctx nat k) q rho js B id :
 id<>14 ->(forall j,In j js ->16+j<>id)->provides G q rho js->provides(G & B)q(under id rho)js.
Proof. intros ne fresh have j hit;unfold under.
 assert(a:(14=?id)=false)by(apply Nat.eqb_neq;lia).
 assert(b:(16+j=?id)=false)by(apply Nat.eqb_neq;now apply fresh).
 rewrite a,b;pose proof(weakening RankSorts _ _ B (have j hit))as t;unfold shift in t;now rewrite rename_application,rename_lift_closed in t.
Qed.
Lemma out_formed {k}(G:Ctx nat k) q op rho pre tail : referenced op(length pre+length tail)->
 function_at G q rho->(forall t,In t tail->Typed G(scoped rho t)(selector_type q))->
 Typed G(out rho q op pre tail)(𝓤 3).
Proof. intros ref fn active;eapply arrow_application;[exact fn|]. apply GroundDegreePointTyping.formed;[unfold args;now rewrite length_app,length_map|].
 intros t [point|other]%in_app_iff;[apply in_map_iff in point as [i [<- _]];apply RelationTables.point_typed_in_context|now apply active].
Qed.
Lemma opened {k} q op pre todo (rho:nat->Term nat k) arg:
 (forall i,In i todo->i<4) ->
 app(scoped rho(motive q op pre todo))(scoped rho arg) =ᵝ
 Arrow(lift_closed J2)(out rho q op pre(arg::map name todo)).
Proof. intros range;unfold motive,padded;cbn [scoped];eapply beta_trans;[apply beta_contract|].
 rewrite subst_arrow,subst_closed;match goal with |- ?a =ᵝ ?b=>enough (E:a=b) by(rewrite E;apply beta_refl) end.
 f_equal;unfold out,want;cbn [scoped];rewrite subst_app;cbn [Nat.eqb];rewrite substitute_shift;f_equal;unfold subst;apply poly_sub.
 unfold evaluation,args;rewrite !map_app,!map_map;cbn [map scoped];f_equal.
 - apply map_ext;intro;apply replace_lift_closed.
 - f_equal;apply map_ext_in;intros t it;apply in_map_iff in it as [i [<- hi]];cbn [scoped].
   assert(e8:(i=?8)=false) by(apply Nat.eqb_neq;pose proof(range _ hi);lia);rewrite e8;apply replace_shift_substitution.
Qed.
Lemma motive_formed {k} (G:Ctx nat k) c op rho pre todo:
 referenced op(length pre+S(length todo)) -> wires G(S c)rho todo ->function_at G(S c)rho->
 Typed G(scoped rho(motive(S c)op pre todo))(Arrow(selector_type(S c))(𝓤 3)).
Proof.
 intros ar ws fn;unfold motive,carrier;cbn [scoped].
 change (@lift_closed k (@selector_type(S c)0)) with (rename (@empty_renaming k)(@selector_type(S c)0)).
 rewrite rename_selector_type;apply(tLam(selector_type_formation (S c) G)).
 unfold padded;cbn [scoped]. eapply(pad_type _ _ 3);[|lia].
 apply out_formed;[cbn [length];now rewrite length_map|apply function_next;[lia|exact fn]|].
 intros t [<-|inside];[apply selector_variable|].
 apply in_map_iff in inside as [i [<- it]];exact(proj1(proj2(around G (S c) rho todo (selector_type(S c)) 8 ltac:(lia) ws i it))).
Qed.
Lemma raised {k} (rho:nat->Term nat k) q op pre j todo:
 (forall i,In i todo->i<4) ->
 shift(out rho q op pre(at_point q j::map name todo))=
 out (under 9 rho) q op (pre++[j])(map name todo).
Proof. intro range;unfold out,want;cbn [scoped];unfold shift;rewrite rename_application;f_equal.
 rewrite rename_as_replace;apply poly_sub;unfold evaluation,args;
 rewrite (map_app (at_point q)pre[j]),<-app_assoc;cbn [map List.app];rewrite !map_app,!map_map;cbn [map].
 f_equal;[apply map_ext;intro;apply replace_lift_closed|].
 f_equal;[apply replace_lift_closed|];apply map_ext_in;intros t it;apply in_map_iff in it as [i [<- hi]];cbn [scoped];unfold under.
 assert(e9:(i=?9)=false)by(apply Nat.eqb_neq;pose proof(range _ hi);lia);rewrite e9;apply eq_sym,rename_as_replace.
Qed.
Lemma end_value {k} (G:Ctx nat k) c op rho pre:
 referenced op(length pre)->Forall(fun i=>i<=c)pre-> function_at G(S c)rho->
 provides G(S c)rho(indices(S c))->Typed G(rho(16+value c op pre))(out rho(S c)op pre []).
Proof.
 intros ref bounded fn fields;pose proof(value_small c op pre bounded)as fit.
 eapply tConv;[apply fields;unfold indices;apply in_seq;lia|apply out_formed;[now rewrite Nat.add_0_r|assumption|intros t []]|].
 unfold out,want,args;cbn [scoped];rewrite app_nil_r;apply beta_app;[reflexivity|symmetry].
 pose proof(rename_equiv (@empty_renaming k) _ _ (action c op pre ref bounded))as eval.
 unfold project,finish in eval;rewrite rename_as_replace in eval at 1.
 erewrite poly_sub in eval;[eassumption|]. unfold evaluation;rewrite !map_map.
 apply map_ext;intro;apply replace_lift_closed.
Qed.

Definition result_name c op vs:=name(16+value c op vs).
Theorem enumerate c op todo : forall pre k(G:Ctx nat k)rho,
 referenced op(length pre+length todo)->Forall(fun j=>j<=c)pre->wires G(S c)rho todo->
 function_at G(S c)rho->provides G(S c)rho(indices(S c))->
 Typed G(scoped rho(split(S c)todo pre(want(S c)op)(result_name c op)))
       (out rho(S c)op pre(map name todo)).
Proof.
 induction todo as [|i rest ih];intros pre k G rho ref nums inputs fn fields.
 - apply end_value;try assumption;now rewrite Nat.add_0_r in ref.
 - assert(ws:wires G(S c)rho rest) by(intros j it;apply inputs;now right).
   assert(range:forall j,In j rest->j<4) by(intros j it;exact(proj1(ws j it))).
   destruct(inputs i (or_introl eq_refl))as [ix [ti di]].
   set(Q:=scoped rho(motive(S c)op pre rest)).
   assert(wq:Typed G Q(Arrow(selector_type(S c))(𝓤 3))) by(apply motive_formed;assumption).
   set(bs:=map(fun j=>lambda 9(closed J2)(split(S c)rest(pre++[j])(want(S c)op)(result_name c op)))(indices(S c))).
   assert(branches:Forall2(fun x t=>Typed G t(app Q x))(points(S c))(map(scoped rho)bs)).
   { unfold points,bs,indices;rewrite map_map;apply map_pairs;intros j hit;apply in_seq in hit.
     eapply tConv;[|exact(arrow_application _ _ _ _ _ wq (RelationTables.point_typed_in_context G (S c) j))|].
     2:{ symmetry;exact(opened _ op pre rest rho (at_point(S c)j) range). }
     cbn [scoped];apply(tLam(lift_closed_typed G _ _ J2_formation)).
     change (Typed (G & lift_closed J2) (scoped (under 9 rho)(split(S c)rest(pre++[j])(want(S c)op)(result_name c op)))
       (shift(out rho(S c)op pre(at_point(S c)j::map name rest)))).
     rewrite raised by assumption;apply ih.
     - rewrite length_app;cbn [length] in *;replace(length pre+1+length rest)with(length pre+S(length rest))by lia;assumption.
     - apply Forall_app;split;[assumption|constructor;[lia|constructor]].
     - apply around;[lia|assumption].
     - apply function_next;[lia|assumption].
     - apply provide_next;[lia|intros;lia|assumption]. }
   pose proof(apply_branches G (S c) _ _ Q _ di wq branches) as family.
   cbn [split];change (Typed G(app(scoped rho(spine bs(call(name(4+i))(motive(S c)op pre rest))))(scoped rho unit2))
                       (out rho(S c)op pre(name i::map name rest))).
   rewrite scoped_spine;eapply (arrow_application _ _ _ (lift_closed J2));[|apply identity_at].
   eapply tConv;[exact family| |exact(opened _ op pre rest rho (name i) range)].
   apply(pad_type _ _ 3);[|lia]. apply out_formed;[cbn [length] in *;now rewrite length_map|assumption|].
   intros t [<-|inside];[exact ti|apply in_map_iff in inside as [j [<- it]];exact(proj1(proj2(ws j it)))].
Qed.
Print Assumptions enumerate.
