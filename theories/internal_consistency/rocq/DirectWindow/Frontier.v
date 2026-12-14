(** Inspect the last false sequent under one finite reading. The witness
    for the implication out of this sequent is independent of the order
    of the primitive inferences. A missing row is interpreted as identity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWindow Require Import Order Ports GroundTerms.
Import ListNotations.
Fixpoint last_bad (bs:list bool) : option nat :=
 match bs with []=>None | b::tl =>
 match last_bad tl with Some i=>Some(S i)|None=>if b then None else Some 0 end end.
Definition chosen bs := match last_bad bs with Some i=>i | None=>0 end.
Lemma clear bs : last_bad bs=None -> Forall (fun b=>b=true) bs.
Proof.
 induction bs as [|b tl ih];simpl;intros ok;constructor.
 - destruct(last_bad tl),b;congruence.
 - apply ih;destruct(last_bad tl);congruence.
Qed.
Lemma boundary bs j : last_bad bs=Some j ->
 j<length bs /\ bits_entry bs j=false /\ (forall i,j<i<length bs -> bits_entry bs i=true).
Proof.
 revert j;induction bs as [|b tl ih];intros j hit;[discriminate|].
 simpl in hit;destruct(last_bad tl)as [k|]eqn:tail.
 - inversion hit;subst j. specialize(ih k eq_refl)as [low [bad later]].
   split;[simpl;lia|split;[exact bad|intros [|i] fit;simpl in fit;[lia|apply later;lia]]].
 - destruct b;[discriminate|];inversion hit;subst j;split;[simpl;lia|split;[reflexivity|]].
   intros [|i] fit;simpl in fit;[lia|]. apply clear in tail;rewrite Forall_forall in tail.
   change(bits_entry tl i=true);apply tail, nth_In;simpl in fit;lia.
Qed.
Lemma selection bs (live:0<length bs) :
 chosen bs<length bs /\
 (bits_entry bs(chosen bs)=true->bits_entry bs 0=true) /\
 (forall i,chosen bs<i<length bs -> bits_entry bs i=true).
Proof.
 unfold chosen;destruct(last_bad bs)as [j|]eqn:hit.
 - destruct(boundary bs j hit)as [lo [bad later]];intuition congruence.
 - split;[exact live|split;[auto|]];intros i fit;apply clear in hit.
   rewrite Forall_forall in hit;apply hit,nth_In;lia.
Qed.
Definition slot (bs:list bool)(args:list nat)(k:nat) :=
 match nth_error args k with Some i=>bits_entry bs i|None=>true end.
Definition rest bs args := forallb(bits_entry bs)(skipn 2 args).
Definition view bs ws := let j:=chosen bs in let args:=row_at ws j in
 [bits_entry bs 0;bits_entry bs j;slot bs args 0;slot bs args 1;rest bs args].
Definition methods (forward:bool) : list wire :=
 [([1],0);([2;3;4],1)] ++ if forward then [([],2);([],3);([],4)] else [].
Lemma premises bs args : slot bs args 0=true -> slot bs args 1=true ->
 rest bs args=true -> forall i, In i args -> bits_entry bs i=true.
Proof.
 destruct args as [|x [|y tail]];cbn [slot rest nth_error skipn];intros a b c i inside.
 - contradiction.
 - destruct inside as [<-|[]];exact a.
 - destruct inside as [<-|[<-|within]];[exact a|exact b|].
   unfold rest in c;simpl in c;rewrite forallb_forall in c;auto.
Qed.
Lemma supplied bs args (all:forall i, In i args -> bits_entry bs i=true) :
 slot bs args 0=true /\ slot bs args 1=true /\ rest bs args=true.
Proof.
 destruct args as [|x [|y tail]];cbn [slot rest nth_error skipn];repeat split;
 try reflexivity;try (apply all;simpl;tauto);apply forallb_forall;intros i inside;apply all;simpl;tauto.
Qed.
Theorem admission bs ws (live:0<length bs)(rules:forall w,In w ws->yes bs w) :
 forall w, In w (methods(scan(length bs)ws)) -> yes(view bs ws) w.
Proof.
 pose(j:=chosen bs);pose(args:=row_at ws j).
 destruct(selection bs live)as [low [root higher]];fold j in low,root,higher.
 assert(local:yes bs(args,j)).
 { destruct(reports ws j)as [found|identity];[apply rules,found|].
   unfold args;rewrite identity;intro hyp;apply hyp;now left. }
 assert(ports:scan(length bs)ws=true ->
   slot bs args 0=true /\ slot bs args 1=true /\ rest bs args=true).
 { intro ordered;apply supplied;intros i used;apply higher.
   unfold scan in ordered;rewrite forallb_forall in ordered.
   specialize(ordered j ltac:(apply in_seq;lia));unfold later in ordered;rewrite forallb_forall in ordered.
   specialize(ordered i used);apply Bool.andb_true_iff in ordered as [a b];split;now apply Nat.ltb_lt. }
 intros w member;unfold methods in member;apply in_app_iff in member as [regular|leaves].
 - destruct regular as [<-|[<-|[]]];intro acquired.
   + apply root;apply (acquired 1);now left.
   + apply local,premises;[apply (acquired 2)|apply (acquired 3)|apply (acquired 4)];simpl;tauto.
 - destruct(scan(length bs)ws)eqn:mode;[|contradiction];destruct(ports eq_refl)as [a [b c]].
   destruct leaves as [<-|[<-|[<-|[]]]];intro unused;assumption.
Qed.
Print Assumptions admission.
