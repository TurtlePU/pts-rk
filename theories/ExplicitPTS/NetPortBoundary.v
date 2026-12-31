From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetUniform NetFrontPorts NetPortVerifier PRAMPatternRules PRAMPortData PRAMPortSerial RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Definition one_out(g:graph NetPortVerifier.symbol Datatypes.unit):=free_names g=[tt] /\bound_linear g /\graph_arity NetPortVerifier.arity g=true /\exposed g.
Lemma data_ports x:names(input x)=map(fun _=>tt)(wires x).
Proof. unfold input;induction x;cbn [PRAMPortData.datum names wires flat_map map]in *;rewrite ?IHx,?IHx1,?IHx2,?IHx3,?map_app,?app_nil_r;reflexivity. Qed.
Lemma data_shape x:term_arity NetPortVerifier.arity(input x)=true.
Proof. unfold input;induction x;cbn [PRAMPortData.datum term_arity length forallb]in *;rewrite ?IHx,?IHx1,?IHx2,?IHx3;try reflexivity;destruct b;reflexivity. Qed.
Lemma data_size x:RAMPortGraph.agents(input x)=NetWords.agents x.
Proof. unfold input;induction x;cbn [PRAMPortData.datum RAMPortGraph.agents NetWords.agents fold_right map]in *;rewrite ?IHx,?IHx1,?IHx2,?IHx3;lia. Qed.
Lemma bit_string xs:wires(stream xs)=[]. Proof. induction xs;cbn;auto. Qed.
Lemma word_string xs:wires(chain(map stream xs))=[]. Proof. induction xs;cbn [chain map wires];now rewrite ?bit_string,?IHxs. Qed.
Lemma closed_bank h i ws t:regular h t->NetWords.words t=map stream ws++List.repeat Blank(2^h-length ws)->Forall(fun x:list bool=>length x<=i)ws->wires t=[].
Proof. intros R E F;apply PRAMPatternRules.closed_wires,(proj1(raw_cost _ _ _ _ R E F)). Qed.
Lemma bank_interface t:wires t=[]->one_out(bank t).
Proof. intro W;unfold one_out,bank;cbn [free_names names flat_map graph_arity term_arity length forallb bound_linear exposed];rewrite data_ports,W,data_shape;repeat split;reflexivity. Qed.
Theorem serial_word_interface ws:one_out(serial_words ws).
Proof. unfold one_out,serial_words,word_state,word_frame,body;cbn [free_names names flat_map map List.app graph_arity term_arity length forallb bound_linear exposed];fold(input(chain(map stream ws)));rewrite data_ports,word_string,data_shape;repeat split;reflexivity. Qed.
Theorem serial_bit_interface c bs:one_out(serial_bits c bs).
Proof. unfold one_out,serial_bits,bit_state,boundary_state,bit_frame,body;cbn [free_names names flat_map map List.app graph_arity term_arity length forallb bound_linear exposed];
 split.
 - change (names(input(stream bs))++(names(input(stream []))++(names(input(unary 0))++(names(input(unary(gapleft 0)))++(names(input(unary(width c 0)))++[tt]))))=[tt]);rewrite !data_ports,!unary_stream,!bit_string;reflexivity.
 - split;[exact I|split;[|exact I]];fold(input(stream bs));fold(input(stream []));fold(input(unary 0));fold(input(unary(gapleft 0)));fold(input(unary(width c 0)));rewrite !data_shape;reflexivity. Qed.
Theorem answer_interface bs:one_out(result bs).
Proof. unfold one_out,result;cbn [free_names names flat_map map graph_arity term_arity length forallb bound_linear exposed];rewrite data_ports,bit_string,data_shape;repeat split;reflexivity. Qed.
Lemma bits_size bs:NetWords.agents(stream bs)=1+length bs. Proof. induction bs;cbn;lia. Qed.
Theorem one_ended c bs:size(serial_bits c bs)=length bs+size(serial_bits c []).
Proof. unfold serial_bits,bit_state,boundary_state,bit_frame,body;cbn [size RAMPortGraph.agents map fold_right List.app];fold(input(stream bs));rewrite data_size,bits_size;cbn [stream PRAMPortData.datum RAMPortGraph.agents map fold_right];lia. Qed.
