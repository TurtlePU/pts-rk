From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixScan RadixReplyTraversal.
Import ListNotations.
Set Implicit Arguments.

Definition bits := list bool.
Definition raw := (bool * bits)%type.
Record lane := Cell { writing:bool; valid:bool; held:bool; remaining:bits; answer:bits }.
Inductive tree := Item (x:lane) | Branch (left_last:tag) (l r:tree).
Fixpoint items t := match t with Item x=>[x]|Branch _ l r=>items l++items r end.
Fixpoint count t := match t with Item _=>1|Branch _ l r=>count l+count r end.
Fixpoint high t := match t with Item _=>0|Branch _ l r=>S(Nat.max (high l)(high r)) end.
Inductive field:=Address|Datum.
Inductive direction:=Up (phase:field)|Down (phase:field)(carry:tag).
Definition sample (p:field)(x:lane) := match p with Address=>true|Datum=>writing x end.
Definition taken (x:lane) := Cell (writing x)(valid x)(hd false (remaining x))(tl(remaining x))(answer x).
Definition pull (p:field)(x:lane) :=if sample p x then taken x else x.
Definition donated (x:lane):tag:=if writing x then Some(held x) else None.
Definition receive (p:field)(v:tag)(x:lane) :=
 if writing x then x else
 match p with
 | Address=>Cell false (valid x && match v with Some b=>Bool.eqb (held x) b|None=>false end) false (remaining x)(answer x)
 | Datum=>Cell false (valid x) false (remaining x)((valid x && match v with Some b=>b|None=>false end)::answer x)
 end.
Definition state := (tag*tree)%type.
Definition join (_:unit)(p q:state):state:=
 (newer(fst p)(fst q),Branch (fst p)(snd p)(snd q)).
Definition on_leaf (d:direction)(x:lane):state:=match d with
 |Up p=>let y:=pull p x in (donated y,Item y)
 |Down p v=>(None,Item(receive p v x)) end.
Definition right (d:direction)(v:tag):=match d with Up p=>Up p|Down p old=>Down p(newer old v) end.
Fixpoint visit d t:state:=match t with Item x=>on_leaf d x
 | Branch s l r=>join tt (visit d l)(visit (right d s) r) end.
Definition opened (p:raw):=Cell (fst p) true false (snd p) [].
Fixpoint initial (t:rope raw):tree:=match t with
|Leaf p=>Item(opened p)|RadixPartition.Fork l r=>Branch None (initial l)(initial r) end.
Inductive request := Load (t:rope raw) | Strip (p:raw) | ReadTag(p:raw)
 | Walk(d:direction)(t:tree) | Take(p:field)(x:lane).
Definition run q : action request unit state:=match q with
 |Load(Leaf p)=>Again(Strip p) |Load(RadixPartition.Fork l r)=>ForkJobs tt (Load l)(Load r)
 |Strip p=>Again(ReadTag p) |ReadTag p=>Emit (None,Item(opened p))
 |Walk d (Branch s l r)=>ForkJobs tt (Walk d l)(Walk (right d s) r)
 |Walk (Up p)(Item x)=>if sample p x then Again(Take p x) else Emit(on_leaf (Up p) x)
 |Walk (Down p v)(Item x)=>Emit(on_leaf (Down p v) x)
 |Take _ x=>Emit(donated(taken x),Item(taken x))
 end.

Lemma initial_shape t : high(initial t)=RadixPartition.height t /\ count(initial t)=RadixPartition.leaves t.
Proof. induction t;[split;reflexivity|];destruct IHt1,IHt2;cbn;split;congruence. Qed.
Lemma visit_shape t : forall d,high(snd(visit d t))=high t /\ count(snd(visit d t))=count t.
Proof. induction t;intro d;[destruct d;split;reflexivity|];destruct (IHt1 d),(IHt2(right d left_last));cbn [visit join snd high count];split;congruence. Qed.
Theorem load_exec t : exists d w,finishes run join (Job(Load t)) d w (None,initial t) /\
 d<=3*RadixPartition.height t+3 /\ w+3=6*RadixPartition.leaves t.
Proof.
 induction t as [x|l [dl [wl [L [Dl Cl]]]] r [dr [wr [R [Dr Cr]]]]].
 - exists 3,3;split;[repeat (eapply again_run;[reflexivity|]);apply emit_run;reflexivity|cbn;lia].
 - destruct (@fork_run _ _ _ run join (Load(RadixPartition.Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl L R) as [d [X D]].
   exists d,(1+(wl+wr+2));split;[exact X|cbn [RadixPartition.height RadixPartition.leaves];lia].
Qed.
Theorem visit_exec t : forall m,exists d w,finishes run join (Job(Walk m t)) d w (visit m t) /\
 d<=3*high t+2 /\ w+3<=5*count t.
Proof.
 induction t as [x|s l L r R];intro m.
 - destruct m as [p|p v].
   + destruct (sample p x) eqn:S.
     * exists 2,2;split;[eapply again_run;[cbn;now rewrite S|apply emit_run;cbn [visit on_leaf run];unfold pull;now rewrite S]|cbn;lia].
     * exists 1,1;split;[apply emit_run;cbn;now rewrite S|cbn;lia].
   + exists 1,1;split;[apply emit_run;reflexivity|cbn;lia].
 - destruct (L m) as [dl [wl [L' [Dl Cl]]]],(R(right m s)) as [dr [wr [R' [Dr Cr]]]].
   destruct (@fork_run _ _ _ run join (Walk m(Branch s l r)) tt (Walk m l) (Walk (right m s) r) _ _ _ _ _ _ ltac:(destruct m;reflexivity) L' R') as [d [X D]].
   exists d,(1+(wl+wr+2));split;[exact X|cbn [high count];lia].
Qed.

Definition sweep (p:field) t:=snd(visit (Down p None)(snd(visit(Up p)t))).
Fixpoint stream p (v:tag) (xs:list lane) : list lane:=match xs with
 | []=>[] |x::tl=>let y:=pull p x in receive p v y::stream p (newer v(donated y)) tl end.
Definition last_in p xs:=RadixScan.summary(map(fun x=>donated(pull p x))xs).
Lemma stream_app p xs ys : forall v,stream p v (xs++ys)=stream p v xs++stream p (newer v(last_in p xs)) ys.
Proof.
 unfold last_in;intro v;rewrite <-RadixScan.accumulator;revert v;induction xs;intro v;cbn;[reflexivity|now rewrite IHxs].
Qed.
Lemma upwards t p : fst(visit(Up p)t)=last_in p (items t).
Proof.
 induction t as [x|s l L r R].
 - change (donated(pull p x)=newer None (donated(pull p x)));destruct(donated(pull p x));reflexivity.
 - change (newer (fst(visit(Up p)l)) (fst(visit(Up p)r))=last_in p(items l++items r)).
   unfold last_in in *;now rewrite map_app,RadixScan.summary_app,L,R.
Qed.
Lemma full_sweep t p : forall v, items(snd(visit(Down p v)(snd(visit(Up p)t))))=stream p v (items t).
Proof.
 induction t as [x|s l L r R];intro v;[reflexivity|].
 change (items(snd(visit(Down p v)(snd(visit(Up p)l)))) ++
     items(snd(visit(Down p(newer v(fst(visit(Up p)l))))(snd(visit(Up p)r))))=
     stream p v (items l++items r)).
 now rewrite L,R,stream_app,upwards.
Qed.
Lemma sweep_shape p t:high(sweep p t)=high t /\ count(sweep p t)=count t.
Proof. unfold sweep;destruct(visit_shape t (Up p)),(visit_shape (snd(visit(Up p)t)) (Down p None));split;congruence. Qed.
