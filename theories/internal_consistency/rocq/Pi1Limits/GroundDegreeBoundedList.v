(** Introduce and eliminate the exact, indexed list of negative
    continuations in the raw R4 case program. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalBounded.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeSelector GroundDegreeSplit GroundDegreeBoundedBranches.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FiniteTables.
Unset Implicit Arguments.

Definition clause {k}(env:nat->Term nat k)n x i:=
 if i<=?n then EqAt(scoped env x)(lift_closed(numeral i)) else LeAt(lift_closed(numeral(S n)))(scoped env x).
Definition semantic {k}(env:nat->Term nat k) xs:=map(scoped env)xs.
Lemma length_choices n x:length(choices n x)=n+2.
Proof. unfold choices,small_atoms,indices;rewrite length_app,length_map,length_seq;cbn;lia. Qed.
Lemma mapped_cases {k}(env:nat->Term nat k)n x:
 FlatOr(semantic env(choices n x))=CaseAt n(scoped env x).
Proof. unfold choices,small_atoms,semantic,CaseAt;rewrite map_app,map_map;reflexivity. Qed.
Lemma scope_flat {k}(env:nat->Term nat k)xs:scoped env(flat xs)=FlatOr(semantic env xs).
Proof. induction xs;[reflexivity|change(Arrow(Neg(scoped env a))(scoped env(flat xs))=Arrow(Neg(scoped env a))(FlatOr(semantic env xs)));now rewrite IHxs]. Qed.
Lemma select_nth {A B} (f:A->B)xs i def other:
 i<length xs->nth i(map f xs)other=f(nth i xs def).
Proof. revert i;induction xs;intros [|i] hi;cbn [length] in hi;try lia;cbn;auto;apply IHxs;lia. Qed.
Lemma numeral_field n x i:i<=S n->nth i(choices n x)bottom=
 if i<=?n then equality x(num i) else order(num(S n))x.
Proof.
 intro hi;unfold choices,small_atoms,indices;destruct(i<=?n)eqn:le.
 - apply Nat.leb_le in le;rewrite app_nth1 by(rewrite length_map,length_seq;lia).
   rewrite(select_nth _ _ _ 0 _);[rewrite seq_nth;[reflexivity|lia]|rewrite length_seq;lia].
 - apply Nat.leb_gt in le;replace i with (S n) by lia;rewrite app_nth2 by(rewrite length_map,length_seq;lia).
   rewrite length_map,length_seq,Nat.sub_diag;reflexivity.
Qed.
Lemma choose_field {k}(env:nat->Term nat k)n x i:i<=S n->
 scoped env(nth i(choices n x)bottom)=clause env n x i.
Proof. intro hi;rewrite numeral_field by assumption;unfold clause;destruct(i<=?n);reflexivity. Qed.
Lemma formed_clause {k}(G:Ctx nat k)env n x i:
 Typed G(scoped env x)(lift_closed Domain)->Typed G(clause env n x i)(𝓤 6).
Proof. intro hx;unfold clause;destruct(i<=?n);
 [apply FunctionalBounded.equality_formation|apply FunctionalBounded.order_formation];
 try exact hx;apply lift_closed_typed,Foundations.numeral_typed. Qed.

Lemma numbered {A}(xs:list A) def : map(fun i=>nth i xs def)(indices(length xs))=xs.
Proof.
 unfold indices;revert def;induction xs as [|a xs ih];intro def;[reflexivity|].
 cbn [length seq map nth];f_equal. rewrite <-seq_shift,map_map;apply ih.
Qed.
Lemma application {k}(G:Ctx nat k)env n x pr h f:
 Typed G(scoped env x)(lift_closed Domain)->Typed G(scoped env pr)(CaseAt n(scoped env x))->
 (forall i,i<=S n->let A:=clause env n x i in Typed(G & A)(scoped(under h env)(f i(name h)))(lift_closed Bottom))->
 Typed G(scoped env(cases n x pr f h))(lift_closed Bottom).
Proof.
 intros tx hp body;unfold cases;rewrite scoped_spine,map_map.
 apply(flat_application G (semantic env(choices n x)) _ _);[rewrite mapped_cases;exact hp|].
 unfold semantic;rewrite <-(numbered (choices n x)bottom) at 1;rewrite map_map,length_choices.
 set(js:=indices(n+2)).
 assert(lim:forall i,In i js->i<=S n)by(intros;apply in_seq in H;lia).
 revert lim;induction js as [|i rest ih];intro lim;constructor.
 - pose proof(lim i(or_introl eq_refl))as hi;cbn [scoped];rewrite choose_field by assumption.
   apply(tLam(formed_clause G env n x i tx));rewrite <-lift_closed_shift;exact(body i hi).
 - apply ih;intros;apply lim;now right.
Qed.

Definition agrees {k l} (f:Fin k->Fin l)(env:nat->Term nat k)(eta:nat->Term nat l):=
 forall i,i<32->rename f(env i)=eta i.
Definition simple t:=forall k l (env:nat->Term nat k)(eta:nat->Term nat l)(f:Fin k->Fin l),
 agrees f env eta->rename f(scoped env t)=scoped eta t.
Lemma low i:i<32->simple(name i).
Proof. intros hi k l env eta f h;apply h,hi. Qed.
Lemma constant t:simple(closed t).
Proof. intros k l env eta f h;apply rename_lift_closed. Qed.
Lemma apply_simple t u:simple t->simple u->simple(call t u).
Proof. intros lt rt k l env eta f h;cbn [scoped];rewrite rename_application,(lt _ _ _ _ _ h),(rt _ _ _ _ _ h);reflexivity. Qed.
Lemma under_large {k} i(env:nat->Term nat k):agrees fsucc env(under(32+i)env).
Proof. intros j lt;unfold under;rewrite (proj2(Nat.eqb_neq j (32+i)) ltac:(lia));reflexivity. Qed.
Lemma moved_clause {k l} n x i env eta (f:Fin k->Fin l):simple x->agrees f env eta->
 rename f(clause env n x i)=clause eta n x i.
Proof. intros sx eq;unfold clause;destruct(i<=?n);unfold EqAt,LeAt;
 rewrite !rename_application,!rename_lift_closed,(sx _ _ _ _ _ eq);reflexivity. Qed.
Definition provided {k}(G:Ctx nat k) env n x js:=forall i,In i js->
 Typed G(env(32+i))(Neg(clause env n x i)).
Definition collect js n x t:=fold_right(fun i b=>lambda(32+i)(negate(nth i(choices n x)bottom))b)t js.
Lemma install js:forall n x t pre k (G:Ctx nat k) env,
 simple x->Typed G(scoped env x)(lift_closed Domain)->NoDup js->
 (forall i,In i js->i<=S n /\ ~In i pre)->provided G env n x pre->
 (forall l (J:Ctx nat l) eta f,Positive.extension G J f->agrees f env eta->
 provided J eta n x (js++pre)->Typed J(scoped eta t)(lift_closed Bottom))->
 Typed G(scoped env(collect js n x t))(FlatOr(map(clause env n x)js)).
Proof.
 induction js as [|i rest ih];intros n x t pre k G env simplex tx dup disjoint old use.
 - apply(use k G env (fun j=>j)(Positive.extension_refl G));[intros j _;apply rename_id|exact old].
 - destruct(disjoint i(or_introl eq_refl))as [hi new].
   set(A:=clause env n x i);set(eta:=under(32+i)env).
   change (Typed G(lam(scoped env(negate(nth i(choices n x)bottom)))(scoped eta(collect rest n x t)))
      (Arrow(Neg A)(FlatOr(map(clause env n x)rest)))).
   cbn [negate scoped bottom];rewrite choose_field by assumption.
   apply(tLam(neg_formation _ _ _ (formed_clause G env n x i tx))).
   rewrite shift_flat,map_map.
   assert(agr:agrees fsucc env eta)by apply under_large.
   assert(moved:forall j,shift(clause env n x j)=clause eta n x j)
    by(intro;apply moved_clause;assumption).
   rewrite (map_ext _ _ moved).
   apply(ih n x t (i::pre));[exact simplex| |now inversion dup| | |].
   + rewrite <-(simplex _ _ _ _ _ agr),lift_closed_shift;apply weakening,tx.
   + intros j found;split;[apply(disjoint j(or_intror found))|].
     intros [<-|bad];[inversion dup;contradiction|apply(disjoint j(or_intror found));assumption].
   + intros j [<-|found].
     * unfold eta,under;rewrite Nat.eqb_refl,<-moved,<-shift_neg;exact(tV _ fzero).
     * assert(ne:32+j<>32+i)by(intro eq;apply new;replace i with j by lia;exact found).
       unfold eta at 1;unfold under;rewrite(proj2(Nat.eqb_neq _ _)ne),<-moved,<-shift_neg.
       apply weakening,old,found.
   + intros l J theta f ext eq supplied.
     apply(use l J theta (fun j=>f(fsucc j)) (Positive.extension_drop _ _ _ _ ext)).
     * intros j lt;rewrite <-(eq j lt),<-(agr j lt),rename_comp;reflexivity.
     * intros j hit;apply supplied;apply in_app_iff;change (i=j \/ In j(rest++pre)) in hit.
       destruct hit as [<-|hit];[right;now left|apply in_app_iff in hit;destruct hit;[now left|right;now right]].
Qed.
Theorem introduction {k}(G:Ctx nat k)env n x t:
 simple x->Typed G(scoped env x)(lift_closed Domain)->
 (forall l (J:Ctx nat l)eta f,Positive.extension G J f->agrees f env eta->
 (forall i,i<=S n->Typed J(eta(32+i))(Neg(clause eta n x i)))->
 Typed J(scoped eta t)(lift_closed Bottom))->
 Typed G(scoped env(bind_choices 32(choices n x)t))(CaseAt n(scoped env x)).
Proof.
 intros sx tx use;unfold bind_choices;rewrite length_choices.
 assert(shape:map(clause env n x)(indices(n+2))=semantic env(choices n x)).
 { unfold semantic;rewrite <-(numbered(choices n x)bottom);rewrite map_map,length_choices;apply map_ext_in.
   intros;rewrite choose_field;[reflexivity|apply in_seq in H;lia]. }
 rewrite <-mapped_cases,<-shape;apply(install _ _ _ _ []);auto.
 - apply seq_NoDup.
 - intros i mem;apply in_seq in mem;split;[lia|tauto].
 - intros i [].
 - intros l J eta f ext eq supplied;apply(use _ _ _ _ ext eq).
   intros i hi;apply supplied;apply in_app_iff;left;apply in_seq;lia.
Qed.
Print Assumptions application.
Print Assumptions introduction.
