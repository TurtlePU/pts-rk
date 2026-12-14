From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetNativeRules NetNativeLocal PRAMCircuitRules PRAMCircuitLocal.
Import ListNotations.
Fixpoint shaped m:=match m with External _ t=>typed t|After _ n|GotLeft _ n=>shaped n|Forked l r=>shaped l && shaped r|_=>true end.
Fixpoint pulse m:NetCircuit.machine*nat:=match m with Return x=>(m,0)|Begin p x=>match p with Op g=>(gate_job g x,1)|Seq p q=>(After q(Begin p x),1)|Par p q=>(Unpack p q x,1)end
 |External o(Done xs)=>match pack o xs with Some x=>(Return x,1)|None=>(m,0)end|External o t=>let '(s,w):=NetNativeLocal.parallel t in(External o s,w)
 |After p(Return x)=>(Begin p x,1)|After p n=>let '(s,v):=pulse n in(After p s,v)
 |Unpack p q(Cell x y)=>(Forked(Begin p x)(Begin q y),1)|Unpack _ _ _=>(m,0)
 |Forked l r=>let '(b,v):=pulse r in match l with Return a=>(GotLeft a b,S v)|_=>let '(a,u):=pulse l in(Forked a b,u+v)end
 |GotLeft x(Return y)=>(Return(Cell x y),1)|GotLeft x n=>let '(s,v):=pulse n in(GotLeft x s,v)end.
Lemma launched g x:shaped(gate_job g x)=true. Proof. destruct g;reflexivity. Qed.
Lemma exact m:shaped m=true->pulse m=round m.
Proof. induction m as [x|p x|o t|p m IH|p q x|l L r R|x m IH];intro H;try solve[reflexivity].
 - destruct t;try reflexivity;match goal with |-pulse(External _ ?t)=_=>pose proof(functional t H)as Eq;change ((let '(s,v):=NetNativeLocal.parallel t in(External o s,v))=(let '(s,v):=tick t in(External o s,v)));now rewrite Eq end.
 - specialize(IH H);destruct m;cbn [pulse round] in IH |- *;try reflexivity;now rewrite IH.
 - cbn [shaped] in H;apply Bool.andb_true_iff in H as [A B];specialize(L A);specialize(R B);cbn [pulse round];rewrite R;destruct(round r);destruct l;cbn [pulse round] in L |- *;try reflexivity;now rewrite L.
 - specialize(IH H);destruct m;cbn [pulse round] in IH |- *;try reflexivity;now rewrite IH. Qed.
Lemma await k t:returning t=false->pulse(After k t)=let '(u,w):=pulse t in(After k u,w).
Proof. destruct t;intro H;try discriminate;reflexivity. Qed.
Lemma pair_await l r:returning l=false->pulse(Forked l r)=let '(b,v):=pulse r in let '(a,w):=pulse l in(Forked a b,w+v).
Proof. destruct l;intro H;try discriminate;reflexivity. Qed.
Lemma right_await x t:returning t=false->pulse(GotLeft x t)=let '(u,w):=pulse t in(GotLeft x u,w).
Proof. destruct t;intro H;try discriminate;reflexivity. Qed.
Lemma answer_or_ready m:{x|m=Return x}+{returning m=false}. Proof. destruct m;[left;eexists;reflexivity|..];right;reflexivity. Qed.
Lemma installed m:shaped m=true->shaped(fst(pulse m))=true.
Proof. induction m as [x|p x|o t|p m IH|p q x|l L r R|x m IH];intro H.
 - reflexivity.
 - destruct p;[apply launched|reflexivity|reflexivity].
 - destruct(returns t)as [[xs ->]|T].
   + cbn [pulse];destruct(pack o xs);[reflexivity|exact H].
   + pose proof(preserved t H)as Shape;assert(E:pulse(External o t)=let '(q,v):=NetNativeLocal.parallel t in(External o q,v))by(destruct t;try reflexivity;exfalso;eapply T;reflexivity);rewrite E;destruct(NetNativeLocal.parallel t);exact Shape.
 - specialize(IH H);destruct(answer_or_ready m)as [[x ->]|T];[reflexivity|rewrite await by exact T;destruct(pulse m);exact IH].
 - destruct x;reflexivity.
 - cbn [shaped] in H;apply Bool.andb_true_iff in H as [A B];specialize(L A);specialize(R B);destruct(answer_or_ready l)as [[x ->]|T].
   + cbn [pulse];destruct(pulse r);exact R.
   + rewrite pair_await by exact T;destruct(pulse l),(pulse r);apply Bool.andb_true_iff;exact(conj L R).
 - specialize(IH H);destruct(answer_or_ready m)as [[y ->]|T];[reflexivity|rewrite right_await by exact T;destruct(pulse m);exact IH]. Qed.
Inductive execution:NetCircuit.machine->nat->nat->tree->Prop:=done x:execution(Return x)0 0 x
 |step m s d v w x:shaped m=true->PRAMCircuitLocal.resolved m s w->pulse m=(s,w)->execution s d v x->execution m(S d)(w+v)x.
Lemma physical m d v x:NetCircuit.runs m d v x->shaped m=true->execution m d v x.
Proof. induction 1 as [out|m s d u w x Live Tick Trail IH];intro Sh;[constructor|]. pose proof(exact m Sh)as E;pose proof(installed m Sh)as T;rewrite E,Tick in T;pose proof(round_exact m)as R;rewrite Tick in R;eapply step with(s:=s)(w:=w);[exact Sh|exact R|rewrite E;exact Tick|exact(IH T)]. Qed.
