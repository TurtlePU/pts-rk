From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetPortNative RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Inductive site:=start|after_copy|open_copy|after_count|parameters|source|receive_source|parse_ports|parse_extra|parse_tape|parse_end|execute|finish.
Inductive label:=host(s:site)|pair|nil|value|failure|copy|count|apply_code|reverse|trim|trimmed
 |generated|generate(second:bool)|pulse|compile|translate|tagged.
Definition yes s:=match s with host _|apply_code|reverse|trim|generate _|compile|translate=>false|_=>true end.
Definition select(fs:bool*bool)(b:bool):=if b then snd fs else fst fs.
Definition arity(fs:bool*bool)s:=match s with host k=>match k with start|after_copy|open_copy|finish=>1
 |parse_extra=>3|parse_tape=>4|parse_end=>5|_=>2 end
 |pair|apply_code|reverse|compile=>2|value|trim|trimmed|generated|translate|tagged=>1|generate b=>if select fs b then 1 else 2|_=>0 end.
Definition cell {A:Set}(x y:term label A):=node pair[x;y].
Definition end_list {A:Set}:term label A:=node nil[].
Definition action {A:Set}(op x k:term label A):=equation op(node apply_code[x;k]).
Definition call {A:Set}(fs:bool*bool)b (x k:term label A):=if select fs b then equation x(node(generate b)[k])else equation end_list(node(generate b)[x;k]).
Definition program {A:Set}(p e t k:term label A):=equation(node pulse[])(node compile[cell end_list(cell p(cell e(cell t end_list)));node translate[k]]).
Definition row fs positive receiver:option(graph label nat):=let a:=var 0 in let b:=var 1 in let d:=var 2 in let e:=var 3 in let t:=var 4 in let z:=var 5 in
 match positive,receiver with
 |value,start=>Some(action(node copy[])a(node(host after_copy)[b]))
 |failure,start=>Some(equation end_list a)
 |value,after_copy=>Some(equation a(node(host open_copy)[b]))
 |pair,open_copy=>Some(action(node count[])b(node(host after_count)[a;d]))
 |value,after_count=>Some(equation a(node reverse[end_list;node trim[node(host parameters)[b;d]]]))
 |trimmed,parameters=>Some(call fs false(cell(cell a end_list)end_list)(node(host source)[b;d]))
 |generated,source=>Some(call fs true(cell a end_list)(node(host receive_source)[b;d]))
 |generated,receive_source=>Some(equation a(node(host parse_ports)[b;d]))
 |pair,parse_ports=>Some(equation b(node(host parse_extra)[a;d;e]))
 |pair,parse_extra=>Some(equation b(node(host parse_tape)[d;a;e;t]))
 |pair,parse_tape=>Some(equation b(node(host parse_end)[d;e;a;t;z]))
 |nil,parse_end=>Some(program a b d(node(host execute)[e;t]))
 |tagged,execute=>Some(action a b(node(host finish)[d]))
 |value,finish=>Some(equation a b)|_,_=>None end.
Definition table fs p n:=match n with host s=>row fs p s|_=>None end.
Definition sites:=[start;after_copy;open_copy;after_count;parameters;source;receive_source;parse_ports;parse_extra;parse_tape;parse_end;execute;finish].
Definition labels:=map host sites++[pair;nil;value;failure;copy;count;apply_code;reverse;trim;trimmed;generated;generate false;generate true;pulse;compile;translate;tagged].
Lemma finite x:In x labels. Proof. destruct x;unfold labels;apply in_or_app;try(left;apply in_map;destruct s;cbn;tauto);right;try destruct second;cbn;tauto. Qed.
Definition good fs p n:=match table fs p n with None=>true|Some g=>yes p&&negb(yes n)&&conserved(free_names g)(seq 0(arity fs p+arity fs n))&&graph_arity(arity fs)g&&(size g<=?12)end.
Lemma verified fs:forallb(fun p=>forallb(good fs p)labels)labels=true.
Proof. destruct fs as [[] []];vm_compute;reflexivity. Qed.
Theorem signature fs:rules_well_formed yes(arity fs)(table fs)12.
Proof. intros p n rhs T;pose proof(proj1(forallb_forall _ _)(verified fs) p(finite p))as C;pose proof(proj1(forallb_forall _ _)C n(finite n))as G;unfold good in G;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in G;destruct G as [[[[P N] F] A] H];repeat split;auto using conservation;
 destruct n as [s| | | | | | | | | | | |b| | | | ];try discriminate;destruct p,s;cbn [table row] in T;try discriminate;inversion T;subst;try apply I;unfold call;destruct(select fs _);exact I. Qed.
