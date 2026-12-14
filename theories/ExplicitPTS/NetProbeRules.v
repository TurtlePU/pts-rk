From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetNativeRules PRAMPatternRules PRAMPatternSelection NetProbeRollback RAMSourceContexts.
Import ListNotations.
(** For a test the principal pair is the probe and the head under test.
    While moving an opaque root or undoing a probe it is the control and
    the return tuple. A static site fixes the arity of that tuple. *)
Inductive operation:=hold_root|observe(wanted actual:head)|put_back|construct(actual:head).
Definition accepted op:=match op with observe a b=>if heq a b then true else false|_=>true end.
Definition ports op:=match op with hold_root|put_back=>1|observe _ h|construct h=>arity h end.
Definition layout op t s:list tree*list tree:=let n:=ports op in let tail:=links n t in let saved:=links(n+t)s in
 match op with hold_root=>(tail,Wire 0::saved)|put_back=>(Wire 0::tail,saved)
 |observe want h=>if heq want h then(links 0 n++tail,saved)else(whole h::tail,saved)
 |construct h=>(whole h::tail,saved)end.
Lemma link_edges n m:flat_map wires(links n m)=seq n m.
Proof. revert n;induction m;intro n;[reflexivity|change(n::flat_map wires(links(S n)m)=n::seq(S n)m);now rewrite IHm]. Qed.
Lemma link_size n m:fold_right Nat.add 0(map agents(links n m))=0.
Proof. revert n;induction m;intro n;[reflexivity|apply IHm]. Qed.
Lemma head_edges h:wires(whole h)=seq 0(arity h). Proof. now destruct h. Qed.
Lemma head_size h:agents(whole h)=1. Proof. now destruct h. Qed.
Lemma edges n t s:seq 0 n++seq n t++seq(n+t)s=seq 0(n+t+s).
Proof. rewrite(seq_app(n+t)s 0),(seq_app n t 0);cbn [Nat.add];rewrite app_assoc;reflexivity. Qed.
Theorem linear op t s:let '(a,b):=layout op t s in Permutation(flat_map wires(a++b))(seq 0(ports op+t+s)) /\fold_right Nat.add 0(map agents(a++b))<=1.
Proof. destruct op as [|h k| |h];cbn [layout ports];try destruct(heq h k);split.
 - rewrite flat_map_app,link_edges;cbn [flat_map wires List.app];rewrite link_edges;rewrite <-(edges 1 t s);cbn [seq List.app];apply Permutation_sym,Permutation_middle.
 - rewrite map_app,fold_right_app;cbn [map agents fold_right Nat.add];rewrite link_size,link_size;lia.
 - rewrite !flat_map_app,!link_edges;rewrite <-app_assoc;rewrite(edges(arity k)t s);apply Permutation_refl.
 - rewrite !map_app,!fold_right_app;rewrite link_size,link_size,link_size;lia.
 - cbn [List.app flat_map];rewrite head_edges,flat_map_app,!link_edges,edges;apply Permutation_refl.
 - cbn [List.app map fold_right];rewrite head_size,map_app,fold_right_app,link_size,link_size;lia.
 - cbn [List.app flat_map wires];rewrite flat_map_app,!link_edges;rewrite <-(edges 1 t s);apply Permutation_refl.
 - cbn [List.app map agents fold_right];rewrite map_app,fold_right_app,link_size,link_size;lia.
 - cbn [List.app flat_map];rewrite head_edges,flat_map_app,!link_edges,edges;apply Permutation_refl.
 - cbn [List.app map fold_right];rewrite head_size,map_app,fold_right_app,link_size,link_size;lia. Qed.
Lemma references (pre xs rest:list tree):map(plug(pre++xs++rest))(links(length pre)(length xs))=xs.
Proof. unfold links;rewrite map_map;induction pre as [|x pre IH];cbn [length List.app Nat.add];[apply lookup_seq|rewrite <-seq_shift,map_map;exact IH]. Qed.
Lemma make_head t h ch:inspect t=Some(h,ch)->forall rest,plug(ch++rest)(whole h)=t.
Proof. destruct t;cbn [inspect];intros H rest;try discriminate;inversion H;reflexivity. Qed.
Definition put env p:=(map(plug env)(fst p),map(plug env)(snd p)).
Lemma placed op (ch tail saved:list tree):length ch=ports op->
 let env:=ch++tail++saved in put env(layout op(length tail)(length saved))=
 match op with hold_root=>(tail,nth 0 ch Nil::saved)|put_back=>(nth 0 ch Nil::tail,saved)
 |observe h k=>if heq h k then(ch++tail,saved)else(plug env(whole k)::tail,saved)|construct h=>(plug env(whole h)::tail,saved)end.
Proof. intros Len env;assert(A:map(plug env)(links 0(length ch))=ch)by(exact(references [] ch(tail++saved)));
 assert(B:map(plug env)(links(length ch)(length tail))=tail)by(apply references);
 assert(C:map(plug env)(links(length ch+length tail)(length saved))=saved)by(unfold env;rewrite <-length_app,app_assoc,<- (app_nil_r saved) at 1;apply references);
 destruct op as [|h k| |h];unfold layout,put;fold env;rewrite <-Len;try destruct(heq h k);cbn [fst snd map];rewrite ?map_app,?A,?B,?C;try reflexivity;
 change(ports _)with 1 in Len;destruct ch as [|x [|y l]];cbn [length] in Len;try discriminate;reflexivity. Qed.
Lemma probes_exact i todo saved:forall rest fields,probe_step i todo saved=Some(rest,fields)->exists op ch tail,
 accepted op=true /\length ch=ports op /\put(ch++tail++saved)(layout op(length tail)(length saved))=(rest,fields).
Proof. destruct i as [|h],todo as [|t tail];intros rest fields G;try discriminate.
 - cbn [probe_step] in G;inversion G;subst rest fields;exists hold_root,[t],tail;split;[reflexivity|split;[reflexivity|apply placed;reflexivity]].
 - cbn [probe_step] in G;destruct(inspect t)as [[k ch]|]eqn:C;[|discriminate];destruct(heq h k)as [->|];[|discriminate];inversion G;subst rest fields.
   assert(N:length ch=arity k)by(destruct t;cbn [inspect] in C;try discriminate;inversion C;reflexivity);exists(observe k k),ch,tail;split;[unfold accepted;destruct(heq k k);congruence|split;[exact N|rewrite placed by exact N;destruct(heq k k);congruence]]. Qed.
Lemma mismatch h t k ch tail saved:inspect t=Some(k,ch)->h<>k->
 accepted(observe h k)=false /\put(ch++tail++saved)(layout(observe h k)(length tail)(length saved))=(t::tail,saved).
Proof. intros C D;unfold accepted;destruct(heq h k);[contradiction|split;[reflexivity|]]. assert(N:length ch=arity k)by(destruct t;cbn [inspect] in C;try discriminate;inversion C;reflexivity);
 rewrite placed by exact N;destruct(heq h k);[contradiction|now rewrite(make_head _ _ _ C)]. Qed.
Lemma rebuilt h ts root tail:rebuild h ts=Some(root,tail)->exists ch,inspect root=Some(h,ch) /\ts=ch++tail /\length ch=arity h.
Proof. destruct h;repeat match goal with |-context [rebuild _ ?xs]=>cbn [rebuild];try discriminate end;
 repeat match goal with |-context [match ?xs with _=>_ end]=>is_var xs;destruct xs;try discriminate end;
 intros E;inversion E;subst;eexists;repeat split;reflexivity. Qed.
Lemma undo_exact p ts saved rest fields:undo p ts saved=Some(rest,fields)->exists op ch tail kept,
 length ch=ports op /\put(ch++tail++kept)(layout op(length tail)(length kept))=(rest,fields).
Proof. destruct p as [|h];cbn [undo].
 - destruct saved as [|x more];[discriminate|];intro E;injection E as <- <-;exists put_back,[x],ts,more;split;[reflexivity|apply placed;reflexivity].
 - destruct(rebuild h ts)as [[x more]|]eqn:R;[|discriminate];intro E;injection E as <- <-;destruct(rebuilt _ _ _ _ R)as [ch [H [Same N]]];exists(construct h),ch,more,saved;split;[exact N|rewrite placed by exact N;now rewrite(make_head _ _ _ H)]. Qed.
Lemma probe_ports i ts saved rest fields:probe_step i ts saved=Some(rest,fields)->length rest+length fields<=length ts+length saved+2.
Proof. destruct ts as [|x more];[discriminate|];destruct i as [|h];cbn [probe_step];[intros H;inversion H;cbn;lia|].
 destruct(inspect x)as [[k ch]|]eqn:H;[|discriminate];destruct(heq h k);[|discriminate];intro E;inversion E;subst;assert(N:length ch<=3)by(destruct x;cbn [inspect] in H;try discriminate;inversion H;cbn;lia);rewrite length_app;cbn;lia. Qed.
Theorem port_bound code ts saved rest fields:walk ts saved code=Some(rest,fields)->length rest+length fields<=length ts+length saved+2*length code.
Proof. revert ts saved;induction code as [|i ps IH];intros ts saved E;[inversion E;cbn;lia|]. cbn [walk] in E;destruct(probe_step i ts saved)as [[a b]|]eqn:Tick;[|discriminate];specialize(IH _ _ E);pose proof(probe_ports _ _ _ _ _ Tick);cbn [length];lia. Qed.
