From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetControl NetCircuit NetInput NetCount NetGates NetCost NetBatch NetUniform NetNumerals NetVerifier NetPhysicalCircuit NetBootFields NetPortVerifier NetPortTravel NetPortHostRun NetPortEngines NetHostTemplates PRAMSourceTape PRAMStencilScript PRAMGeneratorMachine RAMPortGraph.
Import ListNotations NetPortHostRun NetPortEngines.
Set Universe Polymorphism.
Section Counter.
Variables(p q:script)(c:nat).
Context {A:Set}(f:nat->A).
Local Abbreviation go:=(walk NetPortVerifier.positive(NetPortVerifier.table p q c)).
Theorem measured h i ws t o:regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank(2^h-length ws)->Forall(fun x:list bool=>length x<=i)ws->
 let n:=length ws in let pay:=100*(h+i+5)^2 in exists r v,go(balance(payload f t)o)r v(params p q(payload f t)(payload f(nat_word n))o) /\0<r /\r<=pay /\v<=pay*2^h.
Proof. intros R E F n pay;destruct(raw_cost _ _ _ _ R E F)as [C [Height Size]],(copy_program _ C)as [dc [vc [Cp [Dc Vc]]]];
 destruct(physical_length _ _ _ _ R E F)as [bs [d [v [Go [Num [Len [D V]]]]]]];fold n in Num;destruct(trim_trace bs)as [dr [vr [Norm [Dr Vr]]]];rewrite canonical_numeral,Num in Norm;
 set(raw:=payload f t);set(x:=payload f(stream bs));set(y:=payload f(nat_word n));
 pose proof(NetPortEngines.execute p q c f _ _ _ _ _ (node(Host after_copy)[o]) Cp)as Copy;change(go(copy_in p q raw o)dc vc(val(pair_node raw raw)(node(Host after_copy)[o])))in Copy;
 pose proof(NetPortEngines.execute p q c f _ _ _ _ _ (node(Host after_count)[raw;o]) Go)as Count;change(go(count_in p q raw raw o)d v(val x(node(Host after_count)[raw;o])))in Count;
 pose proof(NetPortEngines.trim p q c f raw _ _ _ _ o Norm)as N;change(go(normalize p q raw x o)dr vr(equation(node(label_at p q trimmed)[y])(node(Host parameters)[raw;o])))in N;
 exists(1+(dc+(2+(d+(1+(dr+1)))))),(1+(vc+(2+(v+(1+(vr+1))))));split;[eapply NetPortTravel.link;[apply started|eapply NetPortTravel.link;[exact Copy|eapply NetPortTravel.link;[apply copied|eapply NetPortTravel.link;[exact Count|eapply NetPortTravel.link;[apply NetPortHostRun.counted|eapply NetPortTravel.link;[exact N|apply trimmed_run]]]]]]|];split;[lia|];split.
 - clear -Height Dc Len D Dr;pose proof(pay_bound h i 1 ltac:(lia))as Cap;rewrite !Nat.mul_1_r in Cap;unfold pay;lia.
 - clear -Size Vc Len V Vr;assert(Pos:0<2^h)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia);pose proof(scale_work (7*(h+1)+30) (2^h) Pos)as Extra;
 pose proof(pay_bound h i (2^h) Pos)as Cap;replace(3*(i+3)*2^h)with(3*((i+3)*2^h))in Cap by apply Nat.mul_assoc;unfold pay;lia. Qed.
End Counter.
