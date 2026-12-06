(** Term substitution in the actual Horn motives, including the argument
    which is replaced when a selector branch is taken. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationLaws
 GroundDegreeObservationSize GroundDegreePointTyping.
Import ListNotations Codes Core Structural.
Unset Implicit Arguments.

Definition evaluation {n} (rho:nat->Term nat n) := map (scoped rho).
Lemma poly_sub {m n} (f:Fin m->Term nat n) rho eta q p xs ys :
 map (replace f) (evaluation rho xs)=evaluation eta ys ->
 replace f (scoped rho(interpret q p xs))=scoped eta(interpret q p ys).
Proof.
 intros eqs;induction p;cbn [interpret spine fold_left scoped data];
 try solve [rewrite replace_lift_closed;reflexivity];
 try solve [rewrite !replace_application,replace_lift_closed;now rewrite ?IHp,?IHp1,?IHp2].
 assert(N:forall {a b} (g:a->b) (l:list a) i d,nth i(map g l)(g d)=g(nth i l d)).
 { intros a b g l;induction l;intros [|j] d;cbn;auto. }
 unfold evaluation in eqs.
 pose proof(f_equal(fun l=>nth i l (@lift_closed n Bottom))eqs) as e;cbn beta in e.
 rewrite <- (replace_lift_closed f Bottom) in e at 1.
 rewrite N in e. change (@lift_closed m Bottom) with (scoped rho bottom) in e.
 change (@lift_closed n Bottom) with (scoped eta bottom) in e;now rewrite !N in e.
Qed.
Lemma atom_sub {m n} (f:Fin m->Term nat n) rho eta q a xs ys :
 map (replace f)(evaluation rho xs)=evaluation eta ys ->
 replace f(scoped rho(formula q a xs))=scoped eta(formula q a ys).
Proof. intro env;destruct a as [x y|x y];cbn [formula ends negate spine fold_left scoped bottom data];
 rewrite replace_arrow,!replace_application,!replace_lift_closed;
 rewrite (poly_sub _ _ _ _ x _ _ env),(poly_sub _ _ _ _ y _ _ env);reflexivity. Qed.
Lemma body_sub {m n} (f:Fin m->Term nat n) rho eta q H xs ys :
 map(replace f)(evaluation rho xs)=evaluation eta ys ->
 replace f(scoped rho(body q H xs))=scoped eta(body q H ys).
Proof. intro env;unfold body;induction(hypotheses H);cbn [map arrows fold_right scoped];
 [apply atom_sub,env|rewrite replace_arrow,IHl,(atom_sub _ _ _ _ a _ _ env);reflexivity]. Qed.
Lemma body_ren {m n} (f:Fin m->Fin n) rho eta q H xs ys :
 map(rename f)(evaluation rho xs)=evaluation eta ys ->
 rename f(scoped rho(body q H xs))=scoped eta(body q H ys).
Proof. intro env;rewrite rename_as_replace;apply body_sub.
 rewrite <-env;apply map_ext;intro;symmetry;apply rename_as_replace. Qed.
Lemma bool_closed {n} (rho:nat->Term nat n) bs answer:length bs<=3 ->
 (forallb (fun x=>x)bs=true->answer=true) ->
 scoped rho(bool_leaf bs answer)=lift_closed(finish(bool_leaf bs answer)).
Proof. destruct bs as [|a [|b [|c [|d rest]]]];cbn [length];try lia;
 repeat match goal with t:bool|-_=>destruct t end;cbn [forallb];intros _ ok;
 try solve [specialize(ok eq_refl);discriminate];reflexivity. Qed.
Lemma live_point {n} (G:Ctx nat n) rho c H vs : In H laws ->length vs=arity H ->
 Forall(fun i=>i<=c)vs ->
 Typed G(scoped rho(point_leaf c H vs))(scoped rho(body(S c)H(map(at_point(S c))vs))).
Proof.
 intros law len ok;pose proof(lift_closed_typed G _ _ (point_typed c H vs law len ok)) as cert.
 assert(sync:forall {k} (env:nat->Term nat k),scoped env(point_leaf c H vs)=lift_closed(finish(point_leaf c H vs))).
 { intros;apply bool_closed;[rewrite length_map;apply(law_shape _ law)|].
   intro h;apply(valid c vs H law ok);revert h;generalize(hypotheses H);intro xs;induction xs;cbn;auto;rewrite !Bool.andb_true_iff;intuition. }
 rewrite sync. unfold lift_closed at 2 in cert;unfold finish in cert.
 erewrite body_ren in cert;[eassumption|].
 unfold evaluation;rewrite !map_map;apply map_ext;intro i.
 cbn [at_point scoped];apply rename_lift_closed.
Qed.
Print Assumptions live_point.
