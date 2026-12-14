From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetCircuit NetInput NetPropagate NetVector NetALU NetCount NetGates NetCost NetBatch NetUniform NetNumerals NetSourceApplication NetBootFields NetChosenLayout NetRateAlgebra NetFullSource PRAMSourceTape PRAMStencil PRAMStencilScript PRAMGeneratorMachine RAMScalarKernel.
Import ListNotations.
Inductive site:=CopyRaw|Counted(raw:NetWords.tree)|Trimmed(raw:NetWords.tree)|Verdict.
Inductive phase:=Parameters|Source.
Inductive state:=FromWords(m:NetWords.net)|FromBits(m:NetBits.conf)|Balanced(raw:NetWords.tree)
 |Machine(s:site)(m:NetCircuit.machine)|At(s:site)(x:NetWords.tree)|Generate(k:phase)(raw:NetWords.tree)(m:PRAMGeneratorMachine.machine RAMScalarKernel.machine)
 |Generated(k:phase)(raw out:NetWords.tree)|Compile(raw:NetWords.tree)(m:NetSourceApplication.state)|Halt(answer:NetWords.tree).
Definition generate k raw stencil env:=Generate k raw (enter(emit stencil)env).
Definition step a mode c s:state*nat:=match s with
 |FromWords(Answer t)=>(Balanced t,1)|FromWords p=>match NetWords.fire p with Some q=>(FromWords q,1)|None=>(s,0)end
 |FromBits Rejected=>(Halt Nil,1)|FromBits(Pack(Answer t))=>(Balanced t,1)|FromBits p=>match NetBits.fire c p with Some q=>(FromBits q,1)|None=>(s,0)end
 |Balanced raw=>(Machine CopyRaw(Begin(Op Copy)raw),1)
 |Machine k(Return t)=>(At k t,1)|Machine k m=>let '(t,v):=round m in(Machine k t,v)
 |At CopyRaw(Cell raw again)=>(Machine(Counted raw)(Begin(Op CountInput)again),1)
 |At(Counted raw)data=>(Machine(Trimmed raw)(External One(cell_operation Normalize data)),1)
 |At(Trimmed raw)data=>(generate Parameters raw(boot_params c)(Cell(Cell data Nil)Nil),1)
 |Generate k raw(done x)=>(Generated k raw x,1)|Generate k raw m=>let '(t,v):=PRAMGeneratorMachine.tick m in(Generate k raw t,v)
 |Generated Parameters raw xs=>(generate Source raw(source_job a mode)(Cell xs Nil),1)
 |Generated Source raw(Cell ps(Cell extra(Cell tape Nil)))=>(Compile raw(NetSourceApplication.Start ps extra tape),1)
 |Compile raw(NetSourceApplication.Ready p)=>(Machine Verdict(Begin p raw),1)|Compile raw m=>(Compile raw(NetSourceApplication.step m),1)
 |At Verdict x=>(Halt x,1)|_=>(s,0)end.
Inductive path a mode c:state->nat->nat->state->Prop:=here x:path a mode c x 0 0 x
 |advance x y d v w z:step a mode c x=(y,w)->path a mode c y d v z->path a mode c x(S d)(w+v)z.
Lemma link a m c x d v y:path a m c x d v y->forall r w z,path a m c y r w z->path a m c x(d+r)(v+w)z.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply advance;eauto. Qed.
Lemma one a m c x y:step a m c x=(y,1)->path a m c x 1 1 y.
Proof. intros E;eapply advance with(w:=1);[exact E|constructor]. Qed.
Lemma native a mode c k m d v t:NetCircuit.runs m d v t->path a mode c(Machine k m)(S d)(S v)(At k t).
Proof. induction 1 as [out|m t d u w x Live Tick Trail IH];[apply one;reflexivity|].
 replace(S(w+u))with(w+S u)by lia;eapply advance;[destruct m;try(exfalso;eapply Live;reflexivity);cbn [step];rewrite Tick;reflexivity|exact IH]. Qed.
Lemma generated a mode c k raw m d v y:PRAMGeneratorMachine.path m d v y->forall t,y=done t->
 path a mode c(Generate k raw m)(S d)(S v)(Generated k raw t).
Proof. induction 1 as [x|x u n v w z Live Tick Trail IH];intros t E.
 - subst;apply one;reflexivity.
 - replace(S(w+v))with(w+S v)by lia;eapply advance;[destruct x;try contradiction;cbn [step];rewrite Tick;reflexivity|apply IH,E]. Qed.
Lemma terminal p n s:NetSourceApplication.steps(NetSourceApplication.Ready p)n s->s=NetSourceApplication.Ready p.
Proof. revert s;induction n;intros s E;inversion E;subst;auto. Qed.
Lemma compiled a mode c raw s n t:NetSourceApplication.steps s n t->forall pc,t=NetSourceApplication.Ready pc->
 exists v,v<=S n /\path a mode c(Compile raw s)v v(Machine Verdict(Begin pc raw)).
Proof. induction 1 as [s|s t n E IH];intros pc T;[subst;exists 1;split;[lia|now apply one]|].
 destruct s as [p h tape|p h tape g|g j|p g sc|p g i sc|out].
 6:pose proof(terminal out n t E)as Same;rewrite T in Same;inversion Same;exists 1;split;[lia|now apply one].
 all:destruct(IH pc T)as [q [Q Run]];exists(S q);split;[lia|eapply advance with(w:=1);[reflexivity|exact Run]]. Qed.
Definition bounded a m c x y d v:=exists r w,path a m c x r w y /\r<=d /\w<=v.
Lemma weaken a m c x y d v f g:bounded a m c x y d v->d<=f->v<=g->bounded a m c x y f g.
Proof. intros [r [w [P [R W]]]] D V;exists r,w;intuition lia. Qed.
Lemma join a m c x y z d v r w:bounded a m c x y d v->bounded a m c y z r w->bounded a m c x z(d+r)(v+w).
Proof. intros [i [j [P [I J]]]][k [l [Q [K L]]]];exists(i+k),(j+l);split;[eapply link;eassumption|lia]. Qed.
Lemma single a m c x y:step a m c x=(y,1)->bounded a m c x y 1 1.
Proof. intros E;exists 1,1;split;[now apply one|lia]. Qed.
Lemma pay_bound h i b:0<b->(3*(i+3))*b+((h+1)*(6*h+3*i+20))*b+(7*(h+1)+30)*b<=(100*(h+i+5)^2)*b.
Proof. intro Pos;rewrite <-!Nat.mul_add_distr_r;apply Nat.mul_le_mono_r;cbn [Nat.pow];repeat rewrite Nat.mul_1_r;nia. Qed.
Lemma counted a mode c h i ws t:regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank (2^h-length ws)->Forall(fun x:list bool=>length x<=i)ws->
 let n:=length ws in let pay:=100*(h+i+5)^2 in bounded a mode c(Balanced t)(generate Parameters t(boot_params c)(environment[n][]))pay(pay*2^h).
Proof. intros R E F n pay;destruct(raw_cost _ _ _ _ R E F)as [C [Height Size]],(copy_program _ C)as [dc [vc [Cp [Dc Vc]]]];
 destruct(physical_length _ _ _ _ R E F)as [bits [d [v [Go [Num [Len [D V]]]]]]];fold n in Num;
 destruct(trim_trace bits)as [dr [vr [Norm [Dr Vr]]]];rewrite canonical_numeral,Num in Norm;pose proof(embed _ _ _ _ Norm One _ eq_refl)as Trim;
 assert(B:bounded a mode c(Balanced t)(generate Parameters t(boot_params c)(environment[n][]))(dc+d+dr+12)(vc+v+vr+12)).
 { pose proof(native a mode c CopyRaw _ _ _ _ Cp)as Copy;pose proof(native a mode c(Counted t)_ _ _ _ Go)as Count;pose proof(native a mode c(Trimmed t)_ _ _ _ Trim)as N;
   set(x:=step a mode c);exists(1+(S dc+(1+(S d+(1+(S (S dr)+1)))))),(1+(S vc+(1+(S v+(1+(S (S vr)+1))))));split;[|lia].
   eapply link;[apply one;reflexivity|eapply link;[exact Copy|eapply link;[apply one;reflexivity|eapply link;[exact Count|eapply link;[apply one;reflexivity|eapply link;[exact N|apply one;reflexivity]]]]]]. }
 eapply weaken;[exact B| |].
 - clear -Height Dc Len D Dr;pose proof(pay_bound h i 1 ltac:(lia))as Cap;rewrite !Nat.mul_1_r in Cap;unfold pay;lia.
 - clear -Size Vc Len V Vr.
 assert(Pos:0<2^h)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 pose proof(scale_work (7*(h+1)+30) (2^h) Pos)as Extra.
 pose proof(pay_bound h i (2^h) Pos)as Cap;replace (3*(i+3)*2^h) with (3*((i+3)*2^h)) in Cap by apply Nat.mul_assoc;unfold pay;lia. Qed.
