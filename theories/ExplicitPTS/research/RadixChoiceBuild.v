From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixChoicePorts RadixChoiceWords RadixChoiceIndex.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition bundle:=(nat*nat*list record)%type.
Definition width_ok f(b:bundle):=Forall(width f)(snd b).
Definition mass(bs:list bundle):=fold_right(fun z s=>length(snd z)+s)0 bs.
Fixpoint owners {A:Set} f(bs:list bundle):term label A:=match bs with []=>r Empty[]|((p,e),xs)::tl=>r Owner[field f p;field f e;rows f xs;owners f tl]end.
Fixpoint add_rows f i j db(xs:list record):databases:=match xs with []=>db|x::tl=>add_rows f i(S j)(update f i j db x)tl end.
Fixpoint index f i j db(xs:list bundle):databases:=match xs with []=>db|(_,rs)::tl=>index f(S i)(j+length rs)(add_rows f i j db rs)tl end.
Definition loop {A:Set} f i j db xs(o:term label A):=owner(owners f xs)(field f i)(field f j)(store(fst db))(store(snd db))o.
Definition output {A:Set} f i j db(o:term label A):=equation(c Done[field f i;field f j;store(fst db);store(snd db)])o.
Local Abbreviation run:=(RadixBackendWire.path pos table).
Lemma load_rows {A:Set} f i xs:Forall(width f)xs->forall j db tail(o:term label A),S i<2^f->j+length xs<2^f->valid f db->
 let db':=add_rows f i j db xs in exists d,run(pending f i j db xs(owners f tail)o)d d(loop f(S i)(j+length xs)db' tail o) /\valid f db' /\
 d<=(16*f+20)*length xs+3*f+6.
Proof. induction 1 as[|x xs X W IH];intros j db tail o I J V db'.
 - set(k:=c FinishOwner[field f j;store(fst db);store(snd db);owners f tail;o]).
   pose proof(@advance_at A f i true k I)as B;pose proof(@drop_mem A(digits f i)(c StepOwner[field f(S i);field f j;store(fst db);store(snd db);owners f tail;o]))as C0;
   rewrite digits_length in C0;cbn[length Nat.add]in *;rewrite Nat.add_0_r;exists(1+((1+2*f)+(1+(S f+1))));split;
   [step1;eapply RadixBackendWire.link;[exact B|];step1;eapply RadixBackendWire.link;[exact C0|fire]|split;[exact V|lia]].
 - assert(J0:S j+length xs<2^f)by(cbn[length]in J;lia).
   destruct(@line A f i j db x xs(owners f tail)o I ltac:(lia) V X)as[d[P C0]];
   destruct(IH(S j)(update f i j db x)tail o I J0 (@update_ok f i j db x V X))as[e[Q[Good C1]]].
   change db' with(add_rows f i(S j)(update f i j db x)xs);replace(j+length(x::xs))with(S j+length xs)by(cbn;lia).
   exists(d+e);split;[eapply RadixBackendWire.link;[exact P|exact Q]|split;[exact Good|cbn[length];nia]]. Qed.
Theorem build {A:Set} f xs:Forall(width_ok f)xs->forall i j db(o:term label A),i+length xs<2^f->j+mass xs<2^f->valid f db->
 let final:=index f i j db xs in exists d,run(loop f i j db xs o)d d(output f(i+length xs)(j+mass xs)final o) /\valid f final /\
 d<=(16*f+20)*mass xs+(5*f+13)*length xs+1.
Proof. induction 1 as[|[[p e]rs]xs W X IH];intros i j db o I J V final.
 - cbn[length mass fold_right];rewrite !Nat.add_0_r;exists 1;split;[fire|split;[exact V|lia]].
 - set(k1:=c DroppedFirst[field f e;rows f rs;owners f xs;field f i;field f j;store(fst db);store(snd db);o]);
   set(k2:=c DroppedSecond[rows f rs;owners f xs;field f i;field f j;store(fst db);store(snd db);o]).
   pose proof(@drop_raw A Field(digits f p)k1)as P1;pose proof(@drop_raw A Field(digits f e)k2)as P2;rewrite digits_length in P1,P2.
   change(j+(length rs+mass xs)<2^f)in J;cbn[length]in I.
   destruct(@load_rows A f i rs W j db xs o ltac:(lia)ltac:(lia)V)as[d[P[Good C0]]];
   destruct(IH(S i)(j+length rs)(add_rows f i j db rs)o ltac:(lia)ltac:(lia)Good)as[u[Q[End C1]]].
   change(mass((p,e,rs)::xs))with(length rs+mass xs);cbn[length];replace(i+S(length xs))with(S i+length xs)by lia;rewrite Nat.add_assoc.
   eexists;split;[step1;eapply RadixBackendWire.link;[exact P1|];step1;eapply RadixBackendWire.link;[exact P2|];step1;eapply RadixBackendWire.link;[exact P|exact Q]|split;[exact End|nia]]. Qed.
Print Assumptions build.
