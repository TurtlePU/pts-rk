From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetNativeLocal NetPortSymbols RAMPortGraph RAMPortAlgebra RAMPortInjection NetPortNative RAMPortExposure RAMPortSweep.
Import ListNotations.
Set Universe Polymorphism.
Section Foreign.
Context {T:Set}(i:symbol->T).
Definition body {A:Set}(f:nat->A)t:=place i(drawing(fun j=>var(Some(f j)))t(var None)).
Definition box {A:Set}(f:nat->A)t(out:term T A):graph T A:=fresh(beside(equation(var None)(raise out))(body f t)).
Lemma names_out {A:Set}(f:nat->A)t:occurrences(free_names(body f t))=1.
Proof. unfold body;rewrite boundary;apply(fresh_output(fun j=>var(f j))t). Qed.
Lemma open_box {A:Set}(f:nat->A)t(out:term T A):active t->exposed(box f t out).
Proof. intro Alive;split;[split;[exact I|apply RAMPortInjection.visible,RAMPortExposure.visible]|];cbn [box root_wires root_names];unfold body;
 rewrite visible_roots,root_interface,roots_raised;change((fun j=>@var symbol _ (Some(f j))))with(fun j=>raise(@var symbol A(f j)));rewrite lift_front;
 assert(E:outlet t(@var symbol(option A) None)=[])by(destruct t;try reflexivity;exfalso;eapply Alive;reflexivity);rewrite E,app_nil_r;
 cbn [occurrences root_names List.app filter length];change(S(occurrences(map Some(root_names out)++map Some(frontier(fun j=>var(f j))t)))<=1);
 rewrite none_app,!none_raised;lia. Qed.
Lemma body_reply {A:Set}(f:nat->A)xs:body f(Done xs)=equation(raise(node(i(Reply(count_of(length xs))))(map(fun x=>rename i(cell(fun j=>var(f j))x))xs)))(var None).
Proof. unfold body;cbn [drawing place rename];f_equal;unfold raise;cbn [sub_term];f_equal;rewrite !map_map;apply map_ext;intros x;
 change(rename i(cell(fun j=>raise(@var symbol A(f j)))x)=raise(rename i(cell(fun j=>var(f j))x)));rewrite <-raise_port;apply f_equal;apply RAMPortExposure.raised_cell. Qed.
Lemma forward_reply {A:Set}(f:nat->A)xs(out:term T A):equivalent(box f(Done xs)out)(equation(node(i(Reply(count_of(length xs))))(map(fun x=>rename i(cell(fun j=>var(f j))x))xs))out).
Proof. unfold box;rewrite body_reply;eapply across;[apply forward;cbn [free_names RAMPortGraph.names];rewrite wires_raised,none_app,none_raised;reflexivity|];cbn [sub_graph sub_term lower];rewrite lowered;constructor. Qed.
Variables (pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pos(i s)=positive s)(extension:forall p n,rules(i p)(i n)=option_map(place i)(table p n)).
Theorem maximal_box {A:Set}(f:nat->A)t(out:term T A):typed t=true->active t->
 let '(u,w):=parallel t in exists g,scan pos rules(box f t out)w g /\equivalent g(box f u out).
Proof. intros H X;rewrite functional by exact H;
 pose proof(maximal t H (option A)(fun j=>var(Some(f j)))(var None)ltac:(intro j;exists(Some(f j));reflexivity)(or_introl X))as M;
 destruct(tick t)as [u w];destruct M as [g [Q E]];exists(fresh(beside(equation(var None)(raise out))(place i g)));split.
 - apply inside;apply independent with(i:=0)(j:=w);[apply skip;reflexivity|];eapply RAMPortInjection.available;eassumption.
 - apply under_wire,components;[constructor|apply equivalence,E]. Qed.
Theorem native_box {A:Set}(f:nat->A)t(out:term T A):typed t=true->active t->
 round pos rules(box f t out)(snd(parallel t))(box f(fst(parallel t))out).
Proof. intros H L;pose proof(maximal_box f t out H L)as X;destruct(parallel t)as [u w];destruct X as [g [R E]];
 eapply sweep;[apply same|apply open_box,L|exact R|exact E]. Qed.
End Foreign.
