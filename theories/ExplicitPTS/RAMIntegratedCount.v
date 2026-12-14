From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetCircuit NetInput NetPropagate NetVector NetALU NetCount NetGates NetCost NetBatch NetUniform NetNumerals NetVerifier NetPhysicalCircuit NetBootFields PRAMSourceTape PRAMStencil PRAMStencilScript PRAMWireControl RAMIntegratedVerifier RAMIntegratedStages.
Import ListNotations.
Lemma counted a mode c h i ws t:regular h t->NetWords.words t=map NetBits.stream ws++List.repeat Blank (2^h-length ws)->Forall(fun x:list bool=>length x<=i)ws->
 let n:=length ws in let pay:=100*(h+i+5)^2 in bounded a mode c(outer(Balanced t))(scripted Parameters t(call(root a mode c Parameters)(environment[n][]),[]))pay(pay*2^h).
Proof. intros R E F n pay;destruct(raw_cost _ _ _ _ R E F)as [C [Height Size]],(copy_program _ C)as [dc [vc [Cp [Dc Vc]]]];
 destruct(physical_length _ _ _ _ R E F)as [bits [d [v [Go [Num [Len [D V]]]]]]];fold n in Num;
 destruct(trim_trace bits)as [dr [vr [Norm [Dr Vr]]]];rewrite canonical_numeral,Num in Norm;pose proof(embed _ _ _ _ Norm One _ eq_refl)as Trim;
 assert(B:bounded a mode c(outer(Balanced t))(scripted Parameters t(call(root a mode c Parameters)(environment[n][]),[]))(dc+d+dr+12)(vc+v+vr+12)).
 { pose proof(native a mode c CopyRaw _ _ _ _ Cp eq_refl)as Copy;pose proof(native a mode c(Counted t)_ _ _ _ Go eq_refl)as Count;pose proof(native a mode c(Trimmed t)_ _ _ _ Trim eq_refl)as N;
   exists(1+(S dc+(1+(S d+(1+(S (S dr)+1)))))),(1+(S vc+(1+(S v+(1+(S (S vr)+1))))));split;[|lia].
   eapply link;[apply one;eapply routing;reflexivity|eapply link;[exact Copy|eapply link;[apply one;eapply routing;reflexivity|eapply link;[exact Count|eapply link;[apply one;eapply routing;reflexivity|eapply link;[exact N|apply one;apply routing with(t:=NetSupervisor.outer(generate Parameters t(boot_params c)(environment[n][])));reflexivity]]]]]]. }
 eapply weaken;[exact B| |].
 - clear -Height Dc Len D Dr;pose proof(pay_bound h i 1 ltac:(lia))as Cap;rewrite !Nat.mul_1_r in Cap;unfold pay;lia.
 - clear -Size Vc Len V Vr.
 assert(Pos:0<2^h)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 pose proof(scale_work (7*(h+1)+30) (2^h) Pos)as Extra.
 pose proof(pay_bound h i (2^h) Pos)as Cap;replace (3*(i+3)*2^h) with (3*((i+3)*2^h)) in Cap by apply Nat.mul_assoc;unfold pay;lia. Qed.
