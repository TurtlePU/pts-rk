From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit PRAMGeneratorMachine PRAMWireControl PRAMStaticSites PRAMGeneratorRules PRAMPortData NetPortSymbols NetCircuitSymbols RAMGeneratorBridge RAMPortGraph RAMPortAlgebra RAMPortGenerator.
Import ListNotations.
Set Universe Polymorphism.
Lemma binary_values xs:wires(stream xs)=[]. Proof. induction xs;cbn;auto. Qed.
Lemma closed_code p:RAMPortGraph.names(code var p)=@nil nat.
Proof. induction p as [g|p L q R|p L q R];[destruct g| | ];cbn [code RAMPortGraph.names flat_map];rewrite ?L,?R,?app_nil_r;try reflexivity;apply binary_values || rewrite(PRAMPortData.labels data),binary_values;reflexivity. Qed.
Lemma ports_code p:term_arity aux(code (@var symbol nat)p)=true.
Proof. induction p as [g|p L q R|p L q R];[destruct g| | ];cbn [code term_arity aux NetCircuitSymbols.aux NetCircuitSymbols.code_ports PRAMCircuitRules.symbol length forallb];
 rewrite ?L,?R;try reflexivity;try(apply(PRAMPortData.arities data aux);reflexivity);unfold datum;rewrite (PRAMPortData.arities data aux)by reflexivity;reflexivity. Qed.
Lemma slot_values k rest:spine k rest=spine k []++rest. Proof. destruct k;reflexivity. Qed.
Lemma frame_names ks o:RAMPortGraph.names(frame_tail var ks o)=flat_map wires(fold_right spine [] ks)++RAMPortGraph.names o.
Proof. induction ks as [|k ks IH];[reflexivity|];change(RAMPortGraph.names(node(unwind(frame_site k))(map(datum var)(spine k [])++[frame_tail var ks o]))=flat_map wires(spine k(fold_right spine [] ks))++RAMPortGraph.names o);cbn [RAMPortGraph.names];unfold datum;rewrite flat_map_app,PRAMPortData.fields;cbn [flat_map];rewrite app_nil_r;
 rewrite (slot_values k(fold_right spine [] ks)),flat_map_app,IH,app_assoc;reflexivity. Qed.
Lemma frame_arity ks (o:term symbol nat):term_arity aux o=true->term_arity aux(frame_tail var ks o)=true.
Proof. intro O;induction ks as [|k ks IH];[exact O|];change(term_arity aux(node(unwind(frame_site k))(map(datum var)(spine k [])++[frame_tail var ks o]))=true);
 cbn [term_arity];unfold datum;rewrite length_app,length_map,forallb_app;cbn [forallb length];rewrite IH,PRAMPortData.field_arities by reflexivity;destruct k;reflexivity. Qed.
Lemma static_data x:RAMPortGraph.names(datum var x)=wires x. Proof. apply PRAMPortData.labels. Qed.
Lemma data_ports x:term_arity aux(datum var x)=true. Proof. apply PRAMPortData.arities;reflexivity. Qed.
Ltac operand_length args L:=let a:=fresh in let b:=fresh in let c:=fresh in let d:=fresh in let rest:=fresh in destruct args as [|a [|b [|c [|d rest]]]];cbn [length] in L;try discriminate.
Lemma result_shape op args (o:term symbol nat):length args=outputs op->term_arity aux o=true->
 free_names(start var op args o)=flat_map wires args++RAMPortGraph.names o /\graph_arity aux(start var op args o)=true.
Proof. intros Len O;destruct op;cbn [outputs] in Len;operand_length args Len;
 try match goal with p:script|-_=>destruct p end;try match goal with op:opcode|-_=>destruct op end;
 cbn [RAMPortGenerator.start RAMPortGenerator.invoke RAMPortGenerator.value RAMPortGenerator.demand RAMPortGenerator.scalar_start free_names graph_arity RAMPortGraph.names flat_map term_arity length forallb map aux NetCircuitSymbols.aux NetCircuitSymbols.code_ports PRAMGeneratorRules.inputs RAMScalarRules.controls List.app];
 rewrite ?O,?closed_code,?ports_code,?data_ports,?static_data,?app_nil_r,?app_assoc;split;reflexivity. Qed.
Theorem structure r index:let '(op,args,_) :=r in length args=outputs op->
 free_names(launch var r(var index))=flat_map wires(PRAMGeneratorRules.fields r)++[index] /\bound_linear(launch var r(var index)) /\graph_arity aux(launch var r(var index))=true.
Proof. destruct r as [[op args]ks];intro H;destruct(result_shape op args(frame_tail var ks(var index))H(frame_arity ks (var index) eq_refl))as [B A];
 split;[unfold launch,PRAMGeneratorRules.fields;rewrite B,frame_names,flat_map_app,app_assoc;reflexivity|split;[|exact A]];
 destruct op;operand_length args H;try match goal with p:script|-_=>destruct p end;try match goal with op:opcode|-_=>destruct op end;exact I. Qed.
