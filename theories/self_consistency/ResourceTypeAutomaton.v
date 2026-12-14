(** A seven-state, bottom-up recognizer for the ACTUAL resource type/list
    grammar. Its finite transition table is independent of proof acceptance;
    it checks arbitrary raw trees, including malformed constructor fields. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping.
Import ListNotations.
Module ResourceTypeAutomaton.
Module R := ResourceTyping.ResourceTyping.
Inductive state := Ty | Types | ArrowTag | ConsTag | ArrowFields | ConsFields | Bad.
Definition states := [Ty;Types;ArrowTag;ConsTag;ArrowFields;ConsFields;Bad].
Definition index s := match s with Ty=>0 | Types=>1 | ArrowTag=>2 | ConsTag=>3 |
  ArrowFields=>4 | ConsFields=>5 | Bad=>6 end.
Definition atom_state t := match t with
  NZero=>Ty | GEmpty=>Types | TPi=>ArrowTag | GExtend=>ConsTag | _=>Bad end.
Definition pair_state a b := match a,b with
  | ArrowTag,ArrowFields=>Ty | ConsTag,ConsFields=>Types
  | Types,Ty=>ArrowFields | Ty,Types=>ConsFields | _,_=>Bad end.
Fixpoint classify c := match c with
  | Atom t=>atom_state t | Pair a b=>pair_state(classify a)(classify b) end.
Definition is_type s := match s with Ty=>true | _=>false end.
Definition is_types s := match s with Types=>true | _=>false end.
Definition typeb c := is_type(classify c).
Definition typesb c := is_types(classify c).

Definition meaning c s : Prop := match s with
 | Ty=>R.TypeForm c | Types=>R.TypesForm c
 | ArrowTag=>c=Atom TPi | ConsTag=>c=Atom GExtend
 | ArrowFields=>exists As B,c=Pair As B /\ R.TypesForm As /\ R.TypeForm B
 | ConsFields=>exists A As,c=Pair A As /\ R.TypeForm A /\ R.TypesForm As
 | Bad=>True end.
Lemma classify_sound c : meaning c (classify c).
Proof.
 induction c as[t|a IHa b IHb].
 - destruct t; cbn[meaning classify atom_state]; try exact I; try reflexivity; constructor.
 - cbn[classify]. destruct(classify a), (classify b); cbn[meaning pair_state] in *;
     try exact I.
   + exists a,b; auto.
   + exists a,b; auto.
   + subst a; destruct IHb as[As [B [-> [HA HB]]]]; constructor; assumption.
   + subst a; destruct IHb as[A [As [-> [HA HB]]]]; constructor; assumption.
Qed.
Lemma classify_complete :
 (forall A,R.TypeForm A->classify A=Ty) /\
 (forall As,R.TypesForm As->classify As=Types).
Proof.
 apply R.forms_ind; intros; cbn[R.ground R.arrow R.rnil R.rcons classify atom_state];
   try reflexivity; rewrite H,H0; reflexivity.
Qed.
Theorem typeb_exact c : typeb c=R.typeb c.
Proof.
 apply Bool.eq_true_iff_eq; rewrite R.typeb_exact; split.
 - unfold typeb,is_type; pose proof(classify_sound c)as H;
     destruct(classify c); cbn[meaning]in H; intro E; try discriminate; exact H.
 - intro H; unfold typeb; rewrite(proj1 classify_complete c H); reflexivity.
Qed.
Theorem typesb_exact c : typesb c=R.typesb c.
Proof.
 apply Bool.eq_true_iff_eq; rewrite R.typesb_exact; split.
 - unfold typesb,is_types; pose proof(classify_sound c)as H;
     destruct(classify c); cbn[meaning]in H; intro E; try discriminate; exact H.
 - intro H; unfold typesb; rewrite(proj2 classify_complete c H); reflexivity.
Qed.
Theorem type_ground : typeb R.ground=true.
Proof. reflexivity. Qed.
Theorem types_nil : typesb R.rnil=true.
Proof. reflexivity. Qed.
Theorem type_arrow As B : typeb(R.arrow As B)=typesb As && typeb B.
Proof. rewrite !typeb_exact,!typesb_exact; reflexivity. Qed.
Theorem types_cons A As : typesb(R.rcons A As)=typeb A && typesb As.
Proof. rewrite !typeb_exact,!typesb_exact; reflexivity. Qed.
Theorem malformed_type_is_rejected c : ~R.TypeForm c -> typeb c=false.
Proof. rewrite typeb_exact; intro H; destruct(R.typeb c)eqn:E;[|reflexivity].
 exfalso; apply H,R.typeb_exact,E. Qed.
Theorem malformed_types_are_rejected c : ~R.TypesForm c -> typesb c=false.
Proof. rewrite typesb_exact; intro H; destruct(R.typesb c)eqn:E;[|reflexivity].
 exfalso; apply H,R.typesb_exact,E. Qed.
End ResourceTypeAutomaton.
Print Assumptions ResourceTypeAutomaton.typeb_exact.
Print Assumptions ResourceTypeAutomaton.typesb_exact.
