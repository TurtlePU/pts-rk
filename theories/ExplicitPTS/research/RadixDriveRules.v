From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive control:Set:=Stop|More|Fields|Head|Empty|Keep|Complete|Loop|Select|Save|Feed|Connect.
Definition positive s:=match s with Stop|More|Fields|Head|Empty|Keep|Complete=>true|_=>false end.
Definition arity s:=match s with Stop|Empty=>0|More|Head|Loop|Select=>3|Fields=>5
 |Keep|Complete|Connect=>2|Save|Feed=>4 end.
(** At a level boundary the single output contains both the private
    read/write bank and the archive bank. The latter is consed onto the
    previous archives. A [More] cell contains the next request directory,
    a record of field counters, and the remaining levels. *)
Inductive source:Set:=RankLeaf(change:bool)|RankFork(carry offset left:bool)|Banks|Plan(c:control).
Section Rules.
Context {S:Set}(leaf:bool->S)(fork:bool->bool->bool->S)(iterate open_read next_read to_sort begin_pair to_rank
 start_keys start_rank collect:S)(ctl:control->S).
Definition table (p:source) n:option(graph@{Set Set Set Set} S nat):=let v:=@var S nat in match p,n with
 |RankLeaf b,Loop=>Some(equation(v 2)(node(ctl Select)[node(leaf b)[v 0;v 1];v 3;v 4]))
 |RankFork c o a,Loop=>Some(equation(v 2)(node(ctl Select)[node(fork c o a)[v 0;v 1];v 3;v 4]))
 |Plan Stop,Select=>Some(equation(node(ctl Complete)[v 0;v 1])(v 2))
 |Plan More,Select=>Some(equation(v 3)(node collect[v 0;node(ctl Save)[v 1;v 2;v 4;v 5]]))
 |Banks,Save=>Some(equation(v 2)(node(ctl Feed)[v 0;node(ctl Keep)[v 1;v 4];v 3;v 5]))
 |Plan Fields,Feed=>Some(equation(v 0)(node(ctl Connect)[v 5;node begin_pair[v 1;
   node to_rank[v 2;node start_keys[v 3;node start_rank[v 4;node(ctl Loop)[v 7;v 6;v 8]]]]]]))
 |Plan Head,Connect=>Some(equation(v 0)(node iterate[v 3;node open_read[node next_read[v 1;node to_sort[v 2;v 4]]]]))
 |_,_=>None end.
End Rules.
