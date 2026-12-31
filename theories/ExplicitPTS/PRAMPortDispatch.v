From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetDispatcher NetDispatchCompiled NetDispatchSites
 PRAMPatternRules PRAMDispatchSubstitution PRAMDispatchTemplates PRAMDispatchLocal PRAMCompiledLocal PRAMPortData RAMPortGraph RAMPortAlgebra.
Import ListNotations.
Set Universe Polymorphism.
Inductive symbol:=Data(h:head)|Pulse|Desk(k:NetDispatchCompiled.stage)(q:NetDispatchSites.name)|CodeReady.
Definition positive s:=match s with Desk _ _=>false|_=>true end.
Definition aux s:=match s with Data h=>NetWords.arity h|Pulse=>0|CodeReady=>1
 |Desk _ k=>if pending k then slots k else S(slots k) end.
Definition cells {A:Set}: (nat->term symbol A)->tree->term symbol A:=datum Data.
Definition frame {A:Set}(f:nat->term symbol A) s o:graph symbol A:=match s with
 |running k v=>let xs:=roots v in let q:=site v in
   match pending q,xs with true,x::l=>equation(cells f x)(node(Desk k q)(map(cells f)l++[o]))
   |_,_=>equation(node Pulse [])(node(Desk k q)(map(cells f)xs++[o]))end
 |finished p=>equation(node CodeReady[cells f p])o|stopped=>empty end.
Definition index(q:NetDispatchSites.name)(sig:signal):=PRAMDispatchLocal.inputs q sig.
Definition next k q sig:option NetDispatchCompiled.state:=
 match k,q,sig with
 |NetDispatchCompiled.command,accept,returned_roots=>Some(running NetDispatchCompiled.command(search another(Wire 0)))
 |NetDispatchCompiled.command,reject,returned_roots=>Some(running answer(search[exit_row](Wire 0)))
 |answer,accept,returned_roots=>Some(finished(Wire 0))
 |_,accept,_|_,reject,_=>None
 |_,_,_=>option_map(running k)(PRAMDispatchTemplates.rule q sig)end.
Definition tree_dec(x y:tree):{x=y}+{x<>y}. Proof. decide equality;auto using Nat.eq_dec,Bool.bool_dec. Defined.
Definition patch_dec(x y:patch):{x=y}+{x<>y}. Proof. decide equality;apply tree_dec. Defined.
Definition probe_dec(x y:probe):{x=y}+{x<>y}. Proof. decide equality;apply heq. Defined.
Definition name_dec(x y:NetDispatchSites.name):{x=y}+{x<>y}. Proof. decide equality;auto using Nat.eq_dec,list_eq_dec,probe_dec,patch_dec. Defined.
Definition installed k q:=if in_dec name_dec q(NetDispatchSites.table(pool k))then true else false.
Lemma installed_at k q:In q(NetDispatchSites.table(pool k))->installed k q=true. Proof. unfold installed;destruct(in_dec _ _ _);intuition. Qed.
Definition output(k:NetDispatchCompiled.stage)q sig:=
 if installed k q then option_map(fun s=>frame var s(var(index q sig)))(next k q sig)else None.
Definition table(p n:symbol):option(graph symbol nat):=match p,n with Pulse,Desk k q=>output k q returned_roots
 |Data h,Desk k q=>output k q(PRAMDispatchTemplates.positive h)|_,_=>None end.
Definition finite_names:=[Pulse;CodeReady]++map Data heads++
 flat_map(fun k=>map(Desk k)(NetDispatchSites.table(pool k)))[NetDispatchCompiled.command;answer].
Lemma source_name k q:installed k q=true->In(Desk k q)finite_names.
Proof. unfold installed;destruct(in_dec name_dec q _);[intros _|discriminate];apply in_or_app;right;apply in_or_app;right;apply in_flat_map;exists k;split;[destruct k;cbn;tauto|now apply in_map]. Qed.
Lemma data_name h:In(Data h)finite_names. Proof. apply in_or_app;right;apply in_or_app;left;apply in_map,all_heads. Qed.
Lemma pulse_name:In Pulse finite_names. Proof. now left. Qed.
Local Opaque installed next pool NetDispatchSites.table finite_names.
Lemma output_live k q sig rhs:output k q sig=Some rhs->installed k q=true.
Proof. unfold output;destruct(installed k q);[reflexivity|discriminate]. Qed.
Lemma installed_pair p n rhs:table p n=Some rhs->In p finite_names /\ In n finite_names.
Proof. destruct p as [h| |kp qp| ],n as [hd| |k q| ];cbn [table];try solve[intro E;discriminate E].
 - intros R;split;[apply data_name|apply source_name;exact(output_live _ _ _ _ R)].
 - intros R;split;[apply pulse_name|apply source_name;exact(output_live _ _ _ _ R)].
Qed.
Lemma payload_length s:length(roots s)=slots(site s).
Proof. destruct s;cbn [site slots roots];try reflexivity;apply length_app. Qed.
Lemma principal_slot s:pending(site s)=true->exists x l,roots s=x::l.
Proof. destruct s as [|p ps [|[|h] cs] seen [|x ts] vs| | | ];try discriminate;intros _;exists x,(ts++vs);reflexivity. Qed.
Lemma draw_names k s o:free_names(frame var(running k s)(var o))=edges s++[o].
Proof. unfold frame,cells;destruct(pending(site s))eqn:C;[destruct(principal_slot _ C)as [x [l E]];rewrite E|];
 cbn [free_names names flat_map cells];rewrite flat_map_app,?PRAMPortData.fields;cbn [flat_map names List.app];unfold edges;
 [rewrite E;cbn [flat_map];rewrite PRAMPortData.labels,app_assoc|];reflexivity. Qed.
Definition envelope s:=match s with running _ v=>edges v|finished t=>wires t|stopped=>[]end.
Definition live s:=match s with stopped=>False|_=>True end.
Lemma draw_boundary s o:live s->free_names(frame var s(var o))=envelope s++[o].
Proof. destruct s;[intros _;apply draw_names|intros _;unfold frame,cells;cbn [free_names names flat_map envelope];rewrite PRAMPortData.labels,app_nil_r;reflexivity|contradiction]. Qed.
Lemma charge k s o:RAMPortGraph.size(frame var(running k s)(var o))<=2+PRAMDispatchTemplates.size s.
Proof. unfold frame,cells;destruct(pending(site s))eqn:C;[destruct(principal_slot _ C)as [x [l E]];rewrite E|];
 cbn [RAMPortGraph.size RAMPortGraph.agents map fold_right cells];rewrite map_app,fold_right_app;cbn [map fold_right RAMPortGraph.agents];
 rewrite PRAMPortData.counts;unfold PRAMDispatchTemplates.size;[rewrite E;cbn [map fold_right];rewrite PRAMPortData.count|];lia. Qed.
Lemma draw_arity k s o:graph_arity aux(frame var(running k s)(var o))=true.
Proof. unfold frame;pose proof(payload_length s)as L;destruct(pending(site s))eqn:C;[destruct(principal_slot _ C)as [x [l E]];rewrite E in L|-*|];unfold cells;cbn [graph_arity term_arity aux];
 rewrite C,length_app,length_map;cbn [length] in L|-*;rewrite Nat.eqb_eq in * || idtac.
 all: rewrite ?forallb_app,?PRAMPortData.field_arities,?PRAMPortData.arities by reflexivity;cbn [forallb term_arity andb];
 repeat match goal with |-context [Nat.eqb ?a ?b]=>replace(a=?b)with true by(symmetry;apply Nat.eqb_eq;lia) end;reflexivity.
Qed.
