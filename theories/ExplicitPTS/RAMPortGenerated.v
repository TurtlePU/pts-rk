From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetCircuitSymbols NetCircuitGraph PRAMGeneratorMachine PRAMStencil PRAMStencilScript PRAMWireControl PRAMWireGrade PRAMGeneratorRates RAMGeneratorBridge RAMScalarEngine RAMGeneratorNet RAMStencilGrade RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGenerator RAMPortScriptRuntime RAMPortScriptDynamics.
Import ListNotations.
Set Universe Polymorphism.
Definition enter {S A:Set}:=( @RAMPortScriptRuntime.enter S A).
Definition enter_shape:=@RAMPortScriptRuntime.enter_shape.
Theorem net_generated flags q:linear q=true->concrete q=true->graded flags q=true->
 exists B,polynomial B /\forall K fields,length fields<=length flags->RAMStencilGrade.fields flags K fields->
 forall roots,In(emit q)roots->forall (S A:Set)(j:RAMPortGenerator.symbol->S)(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)),
 (forall x,pos(j x)=RAMPortGenerator.positive x)->(forall p n,rules(j p)(j n)=option_map(place j)(RAMPortGenerator.table roots p n))->
 forall (f:nat->A)(o:term S A),exists d v,RAMPortTrace.path pos rules(enter j f o(emit q)(environment fields []))d v
 (equation(node(j RAMPortGenerator.returned)[rename(fun n=>j(common n))(NetCircuitGraph.data f(build q fields []))])o) /\ d<=B K /\v<=B K.
Proof. intros L C G;destruct(RAMGeneratorNet.generated flags q L C G)as [B [P R]];exists(fun K=>2*B K);split;[apply(poly_mul (fun _=>2) B);auto using poly_const|].
 intros K fs N F roots Mem S A j pos rules Pol Ext f o;destruct(R K fs N F)as [d [v [M [D V]]]];
 destruct(execution j pos rules roots Pol Ext f o _ _ _ _ _ Mem M I)as [n [w [T [N' W]]]];exists n,w;split;[|lia];
 unfold RAMGeneratorBridge.finish in T;rewrite result_graph in T;exact T. Qed.
