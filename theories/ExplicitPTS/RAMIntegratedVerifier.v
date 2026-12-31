From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetVerifier NetSupervisor NetPhysicalCircuit NetBootFields NetDispatchCompiled NetSourceApplication PRAMGeneratorMachine PRAMWireControl PRAMStencilScript RAMScalarEngine RAMGeneratorNet PRAMCircuitRules PRAMCircuitLocal PRAMCodeEntry PRAMCodePattern PRAMPatternRules PRAMPatternSelection.
Import ListNotations.
Inductive state:=host(s:NetSupervisor.state)
 |scripted(k:NetVerifier.phase)(raw:tree)(s:PRAMWireControl.state physical_machine)
 |compiling(raw:tree)(s:NetDispatchCompiled.state).
Definition route s:=match s with
 |NetSupervisor.outer(Generate k raw(enter p x))=>scripted k raw(call p x,[])
 |NetSupervisor.outer(Compile raw(Start ps e tape))=>compiling raw(NetDispatchCompiled.initial ps e tape)
 |_=>host s end.
Definition root a mode c k:=emit(match k with Parameters=>boot_params c|Source=>source_job a mode end).
Section Run.
Variable a:NetChosenLayout.coefficients.
Variable mode:bool.
Variable c:nat.
Inductive moves:state->nat->state->Prop:=
| routing s t:NetSupervisor.arrival a mode c s=Some t->moves(host s)1(route t)
| word_row s t:NetWords.fire s=Some t->moves(host(NetSupervisor.outer(FromWords s)))1(host(NetSupervisor.outer(FromWords t)))
| bit_row s t:NetBits.fire c s=Some t->moves(host(NetSupervisor.outer(FromBits s)))1(host(NetSupervisor.outer(FromBits t)))
| circuit_row k m n w:returning m=false->shaped m=true->PRAMCircuitLocal.resolved m n w->pulse m=(n,w)->
 moves(host(NetSupervisor.outer(Machine k m)))w(host(NetSupervisor.outer(Machine k n)))
| generator_row k raw s t w:RAMGeneratorNet.moves(root a mode c k)s w t->moves(scripted k raw s)w(scripted k raw t)
| generator_exit k raw x t:NetSupervisor.arrival a mode c(NetSupervisor.outer(Generate k raw(done x)))=Some t->
 moves(scripted k raw(returned x,[]))1(route t)
| compile_row raw k s:moves(compiling raw(NetDispatchCompiled.running k s))1(compiling raw(NetDispatchCompiled.step(NetDispatchCompiled.running k s)))
| code_entry raw p:
 In(PRAMCodeEntry.pattern(PRAMCircuitRules.symbol p))PRAMCodeEntry.stock->
 PRAMPatternSelection.choose(PRAMCodeEntry.pattern(PRAMCircuitRules.symbol p))(encode p)=Some(packed(PRAMCodeEntry.code_id(PRAMCircuitRules.symbol p))(PRAMCodeEntry.arguments p))->
 moves(compiling raw(NetDispatchCompiled.finished(encode p)))1(host(NetSupervisor.outer(Machine Verdict(Begin p raw)))).
Inductive path:state->nat->nat->state->Prop:=here x:path x 0 0 x
 |advance x y d v w z:moves x w y->path y d v z->path x(S d)(w+v)z.
Lemma link x d v y:path x d v y->forall r w z,path y r w z->path x(d+r)(v+w)z.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply advance;eauto. Qed.
Lemma one x y:moves x 1 y->path x 1 1 y. Proof. intro R;eapply advance with(w:=1);[exact R|constructor]. Qed.
Definition bounded x y d v:=exists r w,path x r w y /\r<=d /\w<=v.
Lemma weaken x y d v f g:bounded x y d v->d<=f->v<=g->bounded x y f g.
Proof. intros [r [w [P [R W]]]] D V;exists r,w;intuition lia. Qed.
Lemma join x y z d v r w:bounded x y d v->bounded y z r w->bounded x z(d+r)(v+w).
Proof. intros [i [j [P [I J]]]][k [l [Q [K L]]]];exists(i+k),(j+l);split;[eapply link;eassumption|lia]. Qed.
Lemma single x y:moves x 1 y->bounded x y 1 1. Proof. intro P;exists 1,1;split;[apply one,P|lia]. Qed.
End Run.
