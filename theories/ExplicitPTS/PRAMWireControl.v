From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit PRAMStencil PRAMStencilScript PRAMGeneratorMachine PRAMScriptCost PRAMUniformStencil RAMScalarKernel RAMStencilGrade PRAMWireGrade.
Import ListNotations.
(** A waiting site is a single frame on the return wire. The transition
    reads only the active head and, on return, the first waiting frame. *)
Inductive frame:=after (code:script)|right_operand (code:script)(arg:tree)|left_value (t:tree)
 |substitute (value:tree)|restore_join (back right:tree)|next_iteration (body:script)(clock:tree).
Inductive head(e:engine):=returned(value:tree)|call (p:script)(x:tree)|circuit(m:NetCircuit.machine)|scalar(s:payload e)
 |lookup(i:nat)(x:tree)|collect(x y back:tree)|rebuild(back right:tree)|test(p q:script)(flag value:tree)|again(p:script)(clock value:tree).
Arguments returned {e}. Arguments call {e}. Arguments circuit {e}. Arguments scalar {e}. Arguments lookup {e}. Arguments collect {e}. Arguments rebuild {e}. Arguments test {e}. Arguments again {e}.
Definition state e:=(head e*list frame)%type.
Definition discard {e} x:head e:=circuit(Begin(Op Drop)x).
Definition fire {e}(s:state e):state e*nat:=let '(h,k):=s in match h with
 |returned x=>match k with
   |after q::rest=>((call q x,rest),1)|right_operand p y::rest=>((call p y,left_value x::rest),1)
   |left_value t::rest=>((returned(Cell t x),rest),1)
   |substitute v::rest=>match x with Nil=>((returned v,rest),1)|_=>(s,0)end
   |restore_join b y::rest=>match x with Nil=>((rebuild b y,rest),1)|_=>(s,0)end
   |next_iteration p clock::rest=>((again p clock x,rest),1)|[]=>(s,0)end
 |call p x=>match p with native c=>((circuit(Begin c x),k),1)|external o=>((scalar(start e o x),k),1)
   |literal t=>((discard x,substitute t::k),1)|select i=>((lookup i x,k),1)
   |compose a b=>((call a x,after b::k),1)
   |both a b=>match x with Cell l r=>((call a l,right_operand b r::k),1)|_=>(s,0)end
   |PRAMGeneratorMachine.append=>match x with Cell l r=>((collect l r Nil,k),1)|_=>(s,0)end
   |choice a b=>match x with Cell f d=>((test a b f d,k),1)|_=>(s,0)end
   |iterate p=>match x with Cell c v=>((again p c v,k),1)|_=>(s,0)end end
 |circuit (Return t)=>((returned t,k),1)|circuit m=>let '(new,w):=NetCircuit.round m in ((circuit new,k),w)
 |scalar u=>match answer e u with Some x=>((returned x,k),1)|None=>let '(v,w):=advance e u in((scalar v,k),w)end
 |lookup _ Nil=>((returned Nil,k),1)|lookup 0 (Cell x xs)=>((discard xs,substitute x::k),1)
 |lookup (S i) (Cell x xs)=>((discard x,substitute xs::after (select i)::k),1)
 |collect (Cell x xs) y b=>((collect xs y (Cell x b),k),1)|collect Nil y b=>((rebuild b y,k),1)
 |collect x y b=>((discard x,restore_join b y::k),1)
 |rebuild Nil y=>((returned y,k),1)|rebuild (Cell x xs) y=>((rebuild xs (Cell x y),k),1)
 |test p q Nil d=>((call p d,k),1)|test _ q f d=>((discard f,substitute d::after q::k),1)
 |again p Nil x=>((returned x,k),1)|again p (NetWords.Bit false n) x=>((call p x,next_iteration p n::k),1)
 |_ =>(s,0)end.
Fixpoint focus {e}(m:PRAMGeneratorMachine.machine e)(k:list frame):state e:=match m with
 |done t=>(returned t,k)|enter p t=>(call p t,k)|native_run r=>(circuit r,k)|worker u=>(scalar u,k)
 |then_do q n=>focus n (after q::k)|pair_rhs q y n=>focus n (right_operand q y::k)|pair_lhs x n=>focus n (left_value x::k)
 |replace_by t n=>focus n (substitute t::k)|recover b y n=>focus n (restore_join b y::k)|PRAMGeneratorMachine.counted p c n=>focus n (next_iteration p c::k)
 |seek i t=>(lookup i t,k)|gather x y b=>(collect x y b,k)|restore b y=>(rebuild b y,k)
 |PRAMGeneratorMachine.inspect p q t d=>(test p q t d,k)|PRAMGeneratorMachine.repeat p c v=>(again p c v,k)end.
Section Physical.
Context {e:engine}.
Ltac split_pair z:=let I:=fresh "reduction" in destruct z eqn:I.
Ltac inherited IH child waiting:=let t:=fresh "answer_tree" in let L:=fresh "still_running" in destruct(done_or_live e child)as [[t ->]|L];
 [destruct t;reflexivity
 |specialize(IH L waiting);cbn [focus];rewrite IH;destruct(tick child)as [z v]eqn:Eq;
  let T:=fresh "frame" in assert(T:=Eq);match goal with
   |- _=let '(_,_) :=tick (?frame child) in _ =>
    let F:=constr:(fun r:PRAMGeneratorMachine.machine e=>frame r) in
    let Trace:=fresh "frame_tick" in assert(Trace:forall x y w,live x->tick x=(y,w)->tick(F x)=(F y,w)) by(frame_tick F);
    rewrite (Trace _ _ _ L Eq);reflexivity end].
Lemma simulation (m:PRAMGeneratorMachine.machine e):live m->forall k,fire(focus m k)=let '(n,w):=tick m in (focus n k,w).
Proof.
 induction m;intros L k.
 - contradiction.
 - destruct p;destruct t;reflexivity.
 - destruct m;cbn [tick focus fire];repeat match goal with |-context [let '(_,_) := ?t in _]=>destruct t end;reflexivity.
 - cbn [tick focus fire];destruct(answer e s);[reflexivity|destruct(advance e s);reflexivity].
 - inherited IHm m (after q::k).
 - inherited IHm m (right_operand right y::k).
 - inherited IHm m (left_value left::k).
 - inherited IHm m (substitute t::k).
 - destruct i;destruct t;reflexivity.
 - destruct left;reflexivity.
 - inherited IHm m (restore_join back right::k).
 - destruct back;reflexivity.
 - destruct test0;reflexivity.
 - destruct clock;try reflexivity;destruct b;reflexivity.
 - inherited IHm m (next_iteration body clock::k).
Qed.
Inductive trace:state e->nat->nat->state e->Prop:=
 |rest x:trace x 0 0 x
 |contract x y d v w z:fire x=(y,w)->trace y d v z->trace x(S d)(w+v)z.
Lemma execution x d v y:PRAMGeneratorMachine.path x d v y->trace(focus x [])d v(focus y []).
Proof. induction 1;[constructor|eapply contract;[rewrite (simulation x H),H0;reflexivity|exact IHpath]]. Qed.
End Physical.
Theorem source_generator flags q:linear q=true->concrete q=true->graded flags q=true->
 exists budget:nat->nat, polynomial budget /\ forall K f,length f<=length flags->fields flags K f->
 exists d v, @trace RAMScalarKernel.machine (call (emit q) (environment f []),[]) d v (returned(build q f []),[]) /\
 d<=budget K /\ v<=budget K.
Proof. intros L C G;destruct(generated flags q L C G) as [B [P Run]];exists B;split;[exact P|].
 intros K f Len Fits;destruct(Run K f Len Fits)as [d [v [Go Price]]];exists d,v;split;[exact(execution _ _ _ _ Go)|exact Price]. Qed.
