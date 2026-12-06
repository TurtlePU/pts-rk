(** Successive quantifiers may use different finite ranges. A finite list of
    queries has one common choice of ranges that agrees with standard truth.
    Classical logic is a parameter of the existence argument. The finite
    diagram evaluator and the comparison of two diagrams are decidable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window.
Import E ListNotations.
Definition env := nat -> nat.
Definition query := (formula * env)%type.
Fixpoint depth a := match a with
 | All b | Ex b => S(depth b)
 | Imp b c | And b c | Or b c => Nat.max (depth b) (depth c)
 | _ => 0 end.
Fixpoint eval (levels:list nat) v a := match a with
 | Eq s t=>Nat.eqb(term_value v s)(term_value v t)
 | Le s t=>Nat.leb(term_value v s)(term_value v t)
 | Bot=>false
 | Imp b c=>negb(eval levels v b)||eval levels v c
 | And b c=>eval levels v b && eval levels v c
 | Or b c=>eval levels v b || eval levels v c
 | All b=>Observation.scan(fun x=>eval(tl levels)(extend x v)b)(hd 0 levels)
 | Ex b=>negb(Observation.scan(fun x=>negb(eval(tl levels)(extend x v)b))(hd 0 levels))
 end%bool.
Definition correct levels (q:query) := eval levels (snd q)(fst q)=true <-> holds(snd q)(fst q).
Definition open_at b v r : list query := map(fun x=>(b,extend x v))(seq 0 (S r)).
Fixpoint children a v r : list query := match a with
 | All b | Ex b=>open_at b v r
 | And b c | Or b c | Imp b c=>children b v r ++ children c v r
 | _=>[] end.
Lemma opened b v r (x:nat) (fit:x<=r) : In (b,extend x v)(open_at b v r).
Proof. apply in_map_iff;exists x;split;auto;apply in_seq;lia. Qed.
Lemma shorter a : forall v r b w, In (b,w)(children a v r) -> depth b<depth a.
Proof.
 induction a;intros v r b w included;cbn [children depth] in *;try solve [inversion included].
 all: try solve [apply in_app_iff in included as [h|h];
  [pose proof(IHa1 _ _ _ _ h)|pose proof(IHa2 _ _ _ _ h)];lia].
 all: unfold open_at in included;apply in_map_iff in included as [x [eq _]];inversion eq;lia.
Qed.
Definition exact_list levels qs := forall q, In q qs -> correct levels q.
Definition enough a v r := forall levels, exact_list levels (children a v r) -> correct (r::levels)(a,v).
Section Existence.
Variable em : forall P:Prop, P \/ ~P.
Lemma counter (P:nat->Prop) : ~(forall x,P x) -> exists x,~P x.
Proof.
 intros h;destruct(em(exists x,~P x))as [yes|no];auto.
 exfalso;apply h;intro x;destruct(em(P x));auto;exfalso;apply no;eauto.
Qed.
Lemma threshold a : forall v,exists lower,forall r,lower<=r -> enough a v r.
Proof.
 induction a;intros v.
 all: try solve [exists 0;intros r room l ok;first [apply Nat.eqb_eq|apply Nat.leb_le|unfold correct;simpl;intuition discriminate]].
 all: try solve [
   destruct(IHa1 v)as [s first];destruct(IHa2 v)as [t second];exists(Nat.max s t);
   intros r fit l ok;pose proof(first r ltac:(lia) l
    (fun q h=>ok q (in_or_app _ _ _ (or_introl h))))as x;
   pose proof(second r ltac:(lia) l
    (fun q h=>ok q (in_or_app _ _ _ (or_intror h))))as y;
   unfold correct in *;cbn [fst snd eval holds] in *;
   try rewrite Bool.andb_true_iff;try rewrite Bool.orb_true_iff;
   destruct(eval (r::l)v a1), (eval(r::l)v a2);simpl in *;intuition discriminate].
 - destruct(em(forall x, holds(extend x v)a))as [all|no].
   + exists 0;intros r fit l ok;unfold correct;cbn [fst snd eval holds hd tl].
     rewrite Observation.scan_true. split;[auto|]. intros _ i hi.
     apply(proj2(ok _ (opened a v r i hi))),all.
   + destruct(counter _ no)as [x bad];exists x;intros r fit l ok.
     unfold correct;cbn [fst snd eval holds hd tl];rewrite Observation.scan_true.
     split;[intros all;exfalso;apply bad;apply (proj1(ok _ (opened a v r x fit))),all,fit|tauto].
 - destruct(em(exists x, holds(extend x v)a))as [[x yes]|no].
   + exists x;intros r fit l ok;unfold correct;cbn [fst snd eval holds hd tl];rewrite Observation.scan_some.
     split;[intros _;eauto|intros _;exists x;split;[exact fit|apply(proj2(ok _ (opened a v r x fit))),yes]].
   + exists 0;intros r fit l ok;unfold correct;cbn [fst snd eval holds hd tl];rewrite Observation.scan_some.
     split;[intros [x [hx row]];exists x;apply(proj1(ok _ (opened a v r x hx))),row|tauto].
Qed.
Lemma thresholds qs : exists lower,forall r,lower<=r -> forall q,In q qs -> enough(fst q)(snd q)r.
Proof.
 induction qs as [|[a v] qs [s ih]].
 - exists 0;intros r h q [].
 - destruct(threshold a v)as [t choose];exists(Nat.max s t);intros r fit q [<-|inside];
   [apply choose|apply ih];auto;lia.
Qed.
Lemma propositional a : depth a=0 -> forall v, correct [] (a,v).
Proof.
 induction a;intros h v;cbn [depth] in h;try lia.
 all: try solve [apply Nat.eqb_eq|apply Nat.leb_le|unfold correct;simpl;intuition discriminate].
 all: pose proof(IHa1 ltac:(lia) v)as x;pose proof(IHa2 ltac:(lia) v)as y;
   unfold correct in *;cbn [fst snd eval holds] in *;
   destruct(eval [] v a1),(eval [] v a2);simpl in *;intuition discriminate.
Qed.
Theorem finite_cover k : forall (qs:list query) floor,
 (forall q,In q qs->depth(fst q)<=k) ->
 exists levels,length levels=k /\ Forall (Nat.le floor) levels /\ exact_list levels qs.
Proof.
 induction k as [|k ih];intros qs floor depths.
 - exists [];split;[reflexivity|];split;[constructor|].
   intros [a v] h;apply propositional;specialize(depths _ h);simpl in *;lia.
 - destruct(thresholds qs)as [s enough_at].
   pose(r:=Nat.max floor s). pose(subs:=flat_map(fun q=>children(fst q)(snd q)r)qs).
   assert(short:forall q,In q subs -> depth(fst q)<=k).
   { intros [b w] h;apply in_flat_map in h as [[a v] [old sub]].
     specialize(depths _ old);simpl in *;pose proof(shorter a v r b w sub);lia. }
   destruct(ih subs r short)as [l [len [above exact]]]. exists(r::l);split;[simpl;lia|].
   split;[constructor;[unfold r;lia|eapply Forall_impl;[|exact above];unfold r;intros;lia]|].
   intros [a v] old;apply(enough_at r ltac:(unfold r;lia) _ old l).
   intros q used;apply exact;apply in_flat_map;exists(a,v);auto.
Qed.
End Existence.
Print Assumptions finite_cover.
