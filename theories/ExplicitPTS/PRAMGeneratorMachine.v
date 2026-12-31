From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetPropagate NetBatch PRAMSourceTape PRAMStencil.
Import ListNotations.

Inductive opcode:=increment|add|subtract|multiply|half|square_root|bit_depth|two_power|to_unary.
Record engine:Type:=Engine {payload:Type;start:opcode->tree->payload;answer:payload->option tree;advance:payload->payload*nat}.
Inductive script:=native (c:NetCircuit.code)|external (op:opcode)|literal (value:tree)|select (i:nat)|compose (a b:script)
 |both (a b:script)|append|choice (zero nonzero:script)|iterate (body:script).
Inductive machine (e:engine):Type:=done (t:tree)|enter (p:script) (t:tree)|native_run (m:NetCircuit.machine)|worker (s:payload e)
 |then_do (q:script)(m:machine e)|pair_rhs (right:script)(y:tree)(m:machine e)|pair_lhs (left:tree)(m:machine e)
 |replace_by (t:tree)(m:machine e)|seek (i:nat)(t:tree)
 |gather (left right back:tree)|recover (back right:tree)(m:machine e)|restore (back right:tree)|inspect (yes no:script)(test data:tree)
 |repeat (body:script)(clock state:tree)|counted (body:script)(clock:tree)(m:machine e).
Arguments done {e}. Arguments enter {e}. Arguments native_run {e}. Arguments worker {e}. Arguments then_do {e}. Arguments pair_rhs {e}. Arguments pair_lhs {e}.
Arguments replace_by {e}. Arguments seek {e}. Arguments gather {e}. Arguments recover {e}. Arguments restore {e}. Arguments inspect {e}. Arguments repeat {e}. Arguments counted {e}.
Definition erase {e} (t:tree):machine e:=native_run (Begin (Op Drop) t).
Fixpoint tick {e} (m:machine e):machine e*nat:=match m with
 |done _=>(m,0)|enter (native c) t=>(native_run (Begin c t),1)|enter (external op) t=>(worker (start e op t),1)
 |enter (literal x) t=>(replace_by x (erase t),1)|enter (select i) t=>(seek i t,1)
 |enter (compose a b) t=>(then_do b (enter a t),1)
 |enter (both a b) t=>match t with Cell x y=>(pair_rhs b y (enter a x),1)|_=>(m,0) end
 |enter append (Cell x y)=>(gather x y Nil,1)|enter (choice y n) (Cell x d)=>(inspect y n x d,1)
 |enter (iterate p) (Cell k s)=>(repeat p k s,1)
 |native_run (Return t)=>(done t,1)|native_run p=>let '(q,w):=NetCircuit.round p in (native_run q,w)
 |worker s=>match answer e s with Some t=>(done t,1)|None=>let '(u,w):=advance e s in (worker u,w) end
 |then_do b (done t)=>(enter b t,1)|then_do b p=>let '(q,w):=tick p in (then_do b q,w)
 |pair_rhs b t (done x)=>(pair_lhs x (enter b t),1)|pair_rhs b t p=>let '(q,w):=tick p in (pair_rhs b t q,w)
 |pair_lhs x (done y)=>(done (Cell x y),1)|pair_lhs x p=>let '(q,w):=tick p in (pair_lhs x q,w)
 |replace_by x (done Nil)=>(done x,1)|replace_by x p=>let '(q,w):=tick p in (replace_by x q,w)
 |seek _ Nil=>(done Nil,1)|seek 0 (Cell x xs)=>(replace_by x (erase xs),1)
 |seek (S k) (Cell x xs)=>(then_do (select k) (replace_by xs (erase x)),1)
 |gather (Cell x xs) y back=>(gather xs y (Cell x back),1)|gather Nil y back=>(restore back y,1)
 |gather x y back=>(recover back y (erase x),1)
 |recover back y (done Nil)=>(restore back y,1)|recover back y p=>let '(q,w):=tick p in (recover back y q,w)
 |restore Nil y=>(done y,1)|restore (Cell x xs) y=>(restore xs (Cell x y),1)
 |inspect y _ Nil d=>(enter y d,1)|inspect _ n t d=>(then_do n (replace_by d (erase t)),1)
 |repeat _ Nil x=>(done x,1)|repeat p (NetWords.Bit false k) x=>(counted p k (enter p x),1)
 |counted p k (done x)=>(repeat p k x,1)|counted p k a=>let '(b,w):=tick a in(counted p k b,w)
 |_=>(m,0) end.
Definition live {e}(m:machine e):=match m with done _=>False|_=>True end.
Inductive path {e}:machine e->nat->nat->machine e->Prop:=here x:path x 0 0 x
 |step x y d v w z:live x->tick x=(y,w)->path y d v z->path x(S d)(w+v)z.
Definition runs {e}(r:machine e) d v t:=path r d v (done t).
Lemma link e (a:machine e) d v b:path a d v b->forall t u z,path b t u z->path a (d+t)(v+u) z.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply step;eauto. Qed.
Lemma done_or_live e (m:machine e):{t|m=done t}+{live m}.
Proof. destruct m;first [left;eexists;reflexivity|right;exact I]. Qed.
Lemma running e (r:machine e) d v z:runs r d v z->
 forall (wrap:machine e->machine e),
 (forall x,live x->live (wrap x))->
 (forall x y w,live x->tick x=(y,w)->tick (wrap x)=(wrap y,w))->
 path (wrap r) d v (wrap (done z)).
Proof. unfold runs;intro T;remember (done z) as out;induction T;subst;intros;[constructor|eapply step;eauto]. Qed.
Ltac frame_tick wrap:=let x:=fresh "source" in let y:=fresh "target" in let w:=fresh "fee" in
 let Live:=fresh "open_state" in let Tick:=fresh "movement" in intros x y w Live Tick;destruct x;try contradiction;
 match type of Tick with tick ?src = _ =>
 change ((let '(u,k):=tick src in (wrap u,k))=(wrap y,w));now rewrite Tick end.
Lemma then_path e (a:machine e) d v z b:runs a d v z->path (then_do b a) (S d) (S v) (enter b z).
Proof. intro T;pose proof (running _ _ _ _ _ T (then_do b) ltac:(intros;exact I) ltac:(frame_tick (@then_do e b))) as R;
 replace (S d) with (d+1) by lia;replace (S v) with (v+1) by lia;eapply link;[exact R|];eapply step with (w:=1);[exact I|reflexivity|constructor]. Qed.
Lemma native_path e p d v t:NetCircuit.runs p d v t->@runs e (native_run p) (S d)(S v) t.
Proof. induction 1 as [x|p q d v w x Live Tick T IH];[eapply step with (w:=1);[exact I|reflexivity|constructor]|].
 replace (S (w+v)) with (w+S v) by lia;eapply step;[exact I| |exact IH];destruct p;try(exfalso;eapply Live;reflexivity);match type of Tick with NetCircuit.round ?src = _ => change ((let '(u,k):=NetCircuit.round src in (@native_run e u,k))=(@native_run e q,w));now rewrite Tick end.
Qed.

Inductive external_path (e:engine):payload e->nat->nat->tree->Prop:=
 |external_done s t:answer e s=Some t->external_path e s 0 0 t
 |external_step s p d v w t:answer e s=None->advance e s=(p,w)->
      external_path e p d v t->external_path e s (S d) (w+v) t.
Lemma external_runs e s d v t:external_path e s d v t->runs (worker s) (S d) (S v) t.
Proof. induction 1 as [s t H|s p d v w t H A T IH].
 - eapply step with (w:=1);[exact I|cbn [tick];now rewrite H|constructor].
 - replace (S(w+v)) with (w+S v) by lia;eapply step;[exact I|cbn [tick];now rewrite H,A|exact IH].
Qed.
