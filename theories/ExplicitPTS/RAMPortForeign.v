From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetPortSymbols RAMPortGraph RAMPortAlgebra RAMPortInjection NetPortNative NetPortDrawing RAMPortBox.
Import ListNotations.
Set Universe Polymorphism.
Section Foreign.
Context {S:Set}(i:symbol->S).
Definition ports {A:Set}(f:nat->term S A)(o:term S A)(j:option nat):=match j with None=>o|Some k=>f k end.
Definition open_region {A:Set}(f:nat->term S A)t(o:term S A):=sub_graph(ports f o)(body i(fun j=>j)t).
Lemma renamed_body {A:Set}(f:nat->A)t:body i f t=sub_graph(fun j=>var(option_map f j))(body i(fun j=>j)t).
Proof. unfold body;replace(sub_graph(fun j=>@var S _ (option_map f j))(place i(drawing(fun j=>var(Some j))t(var None))))with
 (place i(sub_graph(fun j=>@var symbol _ (option_map f j))(drawing(fun j=>var(Some j))t(var None))))by(exact(plugging i (fun j=>@var symbol _ (option_map f j)) _));
 rewrite sub_draw;reflexivity. Qed.
Lemma reattach {A:Set}(f:nat->A)t(o:term S A):equivalent(box i f t o)(open_region(fun j=>var(f j))t o).
Proof. unfold box;eapply across;[apply forward,names_out|];rewrite renamed_body,graph_comp;unfold open_region;
 replace(sub_graph(fun j=>sub_term (lower o)(var(option_map f j)))(body i(fun j=>j)t))with(sub_graph(ports(fun j=>var(f j))o)(body i(fun j=>j)t)) by(apply graph_ext;now intros []);constructor. Qed.
Lemma relink {A B:Set}(f:nat->term S A)(g:A->term S B)t o:
 sub_graph g(open_region f t o)=open_region(fun j=>sub_term g(f j))t(sub_term g o).
Proof. unfold open_region;rewrite graph_comp;apply graph_ext;now intros []. Qed.
Lemma open_agree {A:Set}(f g:nat->term S A)t o:(forall j,f j=g j)->open_region f t o=open_region g t o.
Proof. intro F;unfold open_region;apply graph_ext;intros[j|];[apply F|reflexivity]. Qed.
End Foreign.
