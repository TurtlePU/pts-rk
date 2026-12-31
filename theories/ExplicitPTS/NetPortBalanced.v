From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetCircuitSymbols NetCircuitGraph NetChosenLayout NetBootFields NetVerificationFunds NetVerifier NetPortVerifier NetHostTemplates NetPortHostRun NetPortEngines NetPortTravel NetPortBudget PRAMStencil PRAMStencilScript PRAMWireGrade PRAMGeneratorMachine PRAMPortSerial RAMIntegratedVerifier RAMStencilGrade RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGenerator RAMPortScriptRuntime RAMPortGenerated.
Import ListNotations.
Set Universe Polymorphism.
Lemma source_entry p q b x o:RAMPortGenerated.enter NetPortVerifier.generator(fun _=>tt)o(entry p q b)x=script_call p q b(PRAMPortSerial.input x)o.
Proof. unfold RAMPortGenerated.enter;rewrite RAMPortScriptRuntime.enter_shape;unfold RAMPortScriptRuntime.read_data,RAMPortScriptRuntime.circuit_label;change(fun n=>NetPortVerifier.generator(common n))with NetPortVerifier.circuit;
 rewrite NetPortEngines.raw_circuit;destruct b;unfold script_call,label_at,entry;cbn [peeks];[destruct q|destruct p];reflexivity. Qed.
Lemma receipt flags t p q c b:PRAMWireGrade.linear t=true->PRAMWireGrade.concrete t=true->graded flags t=true->entry p q b=emit t->generates p q c b flags t.
Proof. intros L C G E;destruct(RAMPortGenerated.net_generated flags t L C G)as [B [Poly Gen]];exists B;split;[exact Poly|];intros K fields N F o;
 assert(I:In(emit t)[p;q])by(rewrite <-E;destruct b;cbn;tauto);
 destruct(Gen K fields N F[p;q] I NetPortVerifier.symbol Datatypes.unit NetPortVerifier.generator NetPortVerifier.positive(NetPortVerifier.table p q c)(fun _=>eq_refl)(generator_table p q c)(fun _=>tt)o)as [d [v [Go [D V]]]];
 rewrite <-E in Go at 1;rewrite (source_entry p q b)in Go;change(fun n=>NetPortVerifier.generator(common n))with NetPortVerifier.circuit in Go;rewrite NetPortEngines.raw_circuit in Go;
 exists d,v;split;[apply NetPortTravel.travel,Go|auto]. Qed.
Theorem balanced_rate mode c:exists a C d,PRAMPortSerial.balanced a mode c C d.
Proof. destruct(sizes(allowance c)mode)as [a Fit];exists a;apply(NetPortBudget.rate mode c a Fit);
 [destruct(pre_valid c)as [L [C G]]|destruct(job_valid a mode)as [L [C G]]];apply receipt;auto. Qed.
