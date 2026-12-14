From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetCircuit NetPhysicalCircuit NetNativeLocal NetCircuitSymbols NetCircuitPortTable NetCircuitGraph NetCircuitTopology NetCircuitWires NetCircuitSweep PRAMCircuitLocal RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortExposure.
Import ListNotations.
Set Universe Polymorphism.
Section Foreign.
Context {T:Set}(i:NetCircuitSymbols.symbol->T).
Definition body {A:Set}(f:nat->A)m:=place i(machine(fun j=>Some(f j))m(var None)).
Definition box {A:Set}(f:nat->A)m(out:term T A):graph T A:=fresh(beside(equation(var None)(raise out))(body f m)).
Lemma open_box {A:Set}(f:nat->A)m(out:term T A):returning m=false->exposed(box f m out).
Proof. intro Live;split;[split;[exact I|apply RAMPortInjection.visible,NetCircuitTopology.visible]|];cbn [box root_wires root_names];unfold body;
 rewrite visible_roots,interface,augmented,roots_raised;
 assert(E:NetCircuitTopology.out m(@var NetCircuitSymbols.symbol(option A)None)=[])by(destruct m;try reflexivity;discriminate);rewrite E,app_nil_r;
 cbn [occurrences root_names List.app filter length];change(S(occurrences(map Some(root_names out)++map Some(roots f m)))<=1);
 rewrite none_app,!none_raised;lia. Qed.
Lemma exit_box {A:Set}(f:nat->A)x(out:term T A):equivalent(box f(Return x)out)(equation(node(i Value)[rename i(data f x)])out).
Proof. unfold box; eapply across;[apply forward;unfold body;rewrite boundary;apply current_output|];
 unfold body;cbn [machine NetCircuitPortTable.value place rename sub_graph sub_term map];rewrite <-data_raise,raise_port,lowered;constructor. Qed.
Variables(pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses(polar:forall s,pos(i s)=NetCircuitSymbols.positive s)(extension:forall p n,rules(i p)(i n)=option_map(place i)(NetCircuitPortTable.table p n)).
Theorem maximal_box {A:Set}(f:nat->A)m(out:term T A):shaped m=true->returning m=false->
 let '(u,w):=pulse m in exists g,scan pos rules(box f m out)w g /\equivalent g(box f u out).
Proof. intros Sh Live;pose proof(NetCircuitSweep.maximal m Sh (option A)(fun j=>Some(f j))(var None)(or_introl Live))as Q;
 destruct(pulse m)as [u w];destruct Q as [g [M E]];exists(fresh(beside(equation(var None)(raise out))(place i g)));split.
 - apply inside;apply independent with(i:=0)(j:=w);[apply skip;reflexivity|];eapply RAMPortInjection.available;eassumption.
 - apply under_wire,components;[constructor|apply equivalence,E]. Qed.
Theorem circuit_box {A:Set}(f:nat->A)m(out:term T A):shaped m=true->returning m=false->round pos rules(box f m out)(snd(pulse m))(box f(fst(pulse m))out).
Proof. intros Sh Live;pose proof(maximal_box f m out Sh Live)as Q;destruct(pulse m)as [u w];destruct Q as [g [M E]];eapply sweep;[constructor|apply open_box,Live|exact M|exact E]. Qed.
Theorem evaluates {A:Set}m d v x(f:nat->A)out:NetCircuit.runs m d v x->shaped m=true->RAMPortTrace.path pos rules(box f m out)d v(box f(Return x)out).
Proof. induction 1 as [out'|m s d u w x Live Tick Trail IH];intro Sh;[constructor|];assert(L:returning m=false)by(destruct m;try reflexivity;exfalso;eapply Live;reflexivity);
 pose proof(circuit_box f m out Sh L)as R;pose proof(NetPhysicalCircuit.exact m Sh)as E;pose proof(installed m Sh)as P;rewrite E,Tick in R,P;econstructor;[exact R|exact(IH P)]. Qed.
End Foreign.
