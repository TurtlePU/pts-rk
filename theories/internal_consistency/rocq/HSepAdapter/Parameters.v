From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Hw Require Syntax.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From TableHierarchy Require Import Check Language.
From ModelQuery Require World Syntax.
From ModelTruth Require Translate Bridge.
From HSepAdapter Require Rename Named.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module L := ModelTruth.Translate.

Lemma term_free t : forall j env k (P:nat->Prop),
 (forall i,P(env i))->(forall l x z,In z(L.free(k l x))-> z=x \/ P z)->
 forall z, In z (L.free(read_term t j env k))-> P z.
Proof.
 induction t as [i|c|g t ih|g s is t it];intros j env k P cover cont z hz;
 cbn [read_term] in hz;try contradiction.
 - destruct(cont _ _ _ hz) as [->|ok];auto.
 - destruct g;[|contradiction].
   eapply ih;[exact cover| |exact hz]. intros l x u inside.
   apply in_remove in inside as [inside ne]. cbn [L.free vh] in inside.
   apply in_app_or in inside as [old|tail];[cbn in old;intuition congruence|].
   destruct(cont _ _ _ tail);intuition congruence.
Qed.
Lemma formula_free p : forall j env (P:nat->Prop),(forall i,P(env i))->
 forall z,In z(L.free(interpret p j env))->P z.
Proof.
 induction p as [s t|i t|i s t|i s t u|p ip q iq|p ip|p ip];intros j env P cover z hz;
 cbn [interpret] in hz;try contradiction.
 - eapply term_free;[exact cover| |exact hz].
   intros l x w hit. eapply (term_free t _ env _ (fun v=>v=x \/ P v));[auto| |exact hit].
   intros next y b bit;cbn in bit;intuition congruence.
 - destruct i;[|contradiction]. eapply term_free;[exact cover| |exact hz].
   intros l x w hit. eapply (term_free t _ env _ (fun v=>v=x \/ P v));[auto| |exact hit].
   intros next y b bit;cbn in bit;intuition congruence.
 - apply in_app_or in hz as [left|right];[eapply ip|eapply iq];eauto.
 - unfold no in hz;cbn [L.free] in hz;rewrite app_nil_r in hz;eapply ip;eauto.
 - apply in_remove in hz as [hit neq].
   assert(h:z=j \/ P z).
   { eapply (ip _ (push j env) (fun u=>u=j \/ P u));[intros [|i];cbn [push];auto|exact hit]. }
   intuition congruence.
Qed.
Definition names p f env := remove Nat.eq_dec (S f)(L.free(Rename.test p f env)).
Definition query p f env := L.lower(S f::names p f env)(Rename.test p f env).
Lemma old_name p f env i : In i(names p f env)-> exists k, i=env k.
Proof.
 unfold names;intros hit;apply in_remove in hit as [old ne].
 assert(a:i=S f \/ exists k,i=env k).
 { apply(formula_free p (S(S f))(push(S f)env) (fun z=>z=S f \/ exists k,z=env k)).
   - intros [|k];[left;reflexivity|right;exists k;reflexivity].
   - exact old. }
 tauto.
Qed.
Lemma covers p f env:incl(L.free(Rename.test p f env))(S f::names p f env).
Proof. intros i hit;destruct(Nat.eq_dec i(S f));[now left|right;apply in_in_remove;auto]. Qed.
Definition params {n}(s:nat->term n) p f env:= map (fun i=>s(Named.reg i))(names p f env).
Lemma locate {n} (s:nat->term n) ns i (hit:In i ns):
 ModelQuery.Syntax.at_slot (map (fun t=>s(Named.reg t))ns)(L.index ns i)=s(Named.reg i).
Proof.
 induction ns as [|j rest ih];[contradiction|]. cbn [map L.index];destruct(i=?j)eqn:eq.
 - apply Nat.eqb_eq in eq;subst;reflexivity.
 - cbn [ModelQuery.Syntax.at_slot nth]. apply ih. destruct hit;[apply Nat.eqb_neq in eq;congruence|assumption].
Qed.
Definition budget p f env:=S(length(names p f env))+ModelQuery.Syntax.depth(query p f env).
Lemma scoped p f env : ModelQuery.Syntax.scoped(query p f env)(S(length(names p f env))).
Proof. apply L.scoped,covers. Qed.
Print Assumptions old_name.
Print Assumptions scoped.
