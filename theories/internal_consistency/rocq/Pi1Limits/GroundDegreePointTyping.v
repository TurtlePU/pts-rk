(** Original classifier of each emitted Horn leaf, with saturated arithmetic
    on the actual finite tables. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRFiniteTables
 DirectRBinaryTables DirectRRelationTables DirectRPositive DirectRFiniteUp.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData
 DirectRFiniteUnaryCongruence DirectRFiniteBinaryCongruence.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationLaws.
Import ListNotations Codes Core Structural NegativeLogic FiniteTables BinaryTables RelationTables.
Unset Implicit Arguments.

Fixpoint referenced p len := match p with
 |arg i=>i<len|origin=>True|next a=>referenced a len
 |plus a b|times a b=>referenced a len /\ referenced b len end.
Definition scoped_atom a len:=let '(x,y):=ends a in referenced x len /\ referenced y len.
Lemma scope H : In H laws -> scoped_atom(conclusion H)(arity H) /\
 Forall (fun a=>scoped_atom a(arity H))(hypotheses H).
Proof. cbn [laws In];intros k;repeat destruct k as [<-|k];try contradiction;
 cbn [conclusion hypotheses arity scoped_atom ends referenced];repeat constructor. Qed.

Definition den {n} (env:nat->Term nat n) q p xs:=scoped env (interpret q p xs).
Lemma formed {n} (G:Ctx nat n) env q p xs:referenced p (length xs) ->
 (forall x,In x xs->Typed G(scoped env x)(selector_type q))->
 Typed G(den env q p xs)(selector_type q).
Proof.
 intros ref vars;induction p;cbn [referenced] in ref;unfold den in *;
 cbn [interpret spine fold_left scoped].
 - apply vars,nth_In;exact ref.
 - apply point_typed_in_context.
 - apply FiniteUnaryCongruence.output_typed;[apply capped_successor_typed|auto].
 - destruct ref;apply FiniteBinaryCongruence.output_typed;[apply capped_addition_typed|auto|auto].
 - destruct ref;apply FiniteBinaryCongruence.output_typed;[apply capped_multiplication_typed|auto|auto].
Qed.
Definition project q p vs:=finish(interpret q p (map(at_point q)vs)).
Lemma read_point q i vs : i<length vs->
 nth i (map(at_point q)vs) bottom=at_point q(nth i vs 0).
Proof. revert i;induction vs;intros [|i] h;cbn in *;try lia;try reflexivity;apply IHvs;lia. Qed.
Lemma value_small c p vs:Forall(fun i=>i<=c)vs->value c p vs<=c.
Proof. intro ok;destruct p;cbn [value];try apply Nat.le_min_l;[apply in_range|lia];auto. Qed.
Theorem action c p vs:referenced p (length vs)->Forall(fun i=>i<=c)vs->
 project (S c) p vs =ᵝ point (S c)(value c p vs).
Proof.
 intros ref ok;induction p;cbn [referenced] in ref; unfold project in *;
 cbn [interpret value spine fold_left];unfold finish in *;cbn [scoped];
 cbn [data FiniteData.data_arguments nth scoped];rewrite ?lift_closed_zero.
 - rewrite read_point by assumption;cbn [at_point scoped];now rewrite lift_closed_zero.
 - reflexivity.
 - rewrite Nat.min_comm. eapply beta_trans;[eapply beta_app;[reflexivity|auto]|].
   apply capped_successor_action;pose proof(value_small c p vs ok);lia.
 - destruct ref;rewrite Nat.min_comm. eapply beta_trans;
   [eapply beta_app;[eapply beta_app;[reflexivity|auto]|auto]|].
   apply capped_addition_action;pose proof(value_small c p1 vs ok);pose proof(value_small c p2 vs ok);lia.
 - destruct ref;rewrite Nat.min_comm. eapply beta_trans;
   [eapply beta_app;[eapply beta_app;[reflexivity|auto]|auto]|].
   apply capped_multiplication_action;pose proof(value_small c p1 vs ok);pose proof(value_small c p2 vs ok);lia.
Qed.
Lemma atom_action c a vs:scoped_atom a(length vs)->Forall(fun i=>i<=c)vs->
 finish(formula(S c)a(map(at_point(S c))vs))=ᵝ Neg(entry(truth c a vs)).
Proof.
 destruct a as [x y|x y];intros [rx ry] ok.
 all: cbn [formula truth ends negate spine fold_left];unfold finish;cbn [scoped bottom data FiniteData.data_arguments nth];apply arrow_beta;[|reflexivity].
 all: cbn [spine fold_left scoped data FiniteData.data_arguments nth];try rewrite lift_closed_zero;eapply beta_trans;[eapply beta_app;[eapply beta_app;[reflexivity|exact(action c x vs rx ok)]|exact(action c y vs ry ok)]|].
 all:apply relation_table_action;pose proof(value_small c x vs ok);pose proof(value_small c y vs ok);lia.
Qed.
Lemma atom_formed {n} (G:Ctx nat n) env q a xs:scoped_atom a(length xs)->
 (forall x,In x xs->Typed G(scoped env x)(selector_type q))->
 Typed G(scoped env(formula q a xs))(𝓤 2).
Proof. destruct a as [x y|x y];intros [sx sy] v;apply neg_formation;
 idtac.
 all: cbn [formula ends spine fold_left scoped] ;
 eapply arrow_application;[eapply arrow_application;[|apply(formed G env q x xs sx v)]|apply(formed G env q y xs sy v)].
 all:pose proof(lift_closed_typed G _ _ (relation_table_typed q
   ltac:(first [exact Nat.eqb|exact Nat.leb]))) as h.
 all:unfold lift_closed at 2 in h;rewrite !rename_arrow,!rename_selector_type in h.
 all:first [exact h|clear h;pose proof(lift_closed_typed G _ _ (relation_table_typed q Nat.leb)) as h;
 unfold lift_closed at 2 in h;rewrite !rename_arrow,!rename_selector_type in h;exact h].
Qed.
Definition level (asms:list atom):=match asms with []=>2|_=>3 end.
Lemma telescope_formed {n} (G:Ctx nat n) env q xs a ps:
 (forall x,In x xs->Typed G(scoped env x)(selector_type q))->
 scoped_atom a(length xs)->Forall(fun h=>scoped_atom h(length xs))ps->
 Typed G(scoped env(arrows(formula q a xs)(map(fun p=>formula q p xs)ps)))(𝓤(level ps)).
Proof. intros vars final hs;induction hs;cbn [level map arrows fold_right scoped].
 - apply atom_formed;assumption.
 - destruct l;[apply(arrow_formation _ _ _ 2 2)|apply(arrow_formation _ _ _ 2 3)];try exact IHhs;apply atom_formed;assumption.
Qed.
Lemma telescope_action c vs a ps:Forall(fun i=>i<=c)vs->scoped_atom a(length vs)->
 Forall(fun h=>scoped_atom h(length vs))ps->
 finish(arrows(formula(S c)a(map(at_point(S c))vs))
  (map(fun p=>formula(S c)p(map(at_point(S c))vs))ps)) =ᵝ
 boolean_horn(map(fun p=>truth c p vs)ps)(truth c a vs).
Proof. intros ok final hs;induction hs;[now apply atom_action|].
 cbn [map boolean_horn Positive.Arrows fold_right arrows].
 apply arrow_beta;[apply(atom_action c x vs H ok)|exact IHhs].
Qed.
Theorem point_typed c H vs : In H laws -> length vs=arity H -> Forall(fun i=>i<=c)vs ->
 Typed ε (finish(point_leaf c H vs)) (finish(body(S c)H(map(at_point(S c))vs))).
Proof.
 intros law len ok;destruct(scope H law) as [last hyps];rewrite <-len in last,hyps.
 eapply tConv;[exact(proj1(point_certificate c H vs law ok))| |].
 - unfold body,finish;eapply telescope_formed;rewrite ?length_map;try assumption.
   intros x [i [<- _]]%in_map_iff;apply point_typed_in_context.
 - symmetry;apply telescope_action;assumption.
Qed.
Print Assumptions point_typed.
