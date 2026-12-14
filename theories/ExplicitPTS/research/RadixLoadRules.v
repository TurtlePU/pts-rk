From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Cell|End|Boot|Read|Get|Use|Check|Drain|After|FinishBank.
Definition positive c:=match c with Cell|End|Boot=>true|_=>false end.
Definition arity c:=match c with Cell=>4|End=>0|Boot=>5|Read|Get=>2|Use=>1|Check=>2|Drain=>3|After=>4|FinishBank=>5 end.
Inductive item:Set:=Stop|More|Complete|Keep|Empty|Ack|Banks|Own(c:cmd).
(** The list arrives in descending level order. Each return puts the
    newly built instruction ahead of the instructions already produced. *)
Definition table {S:Set}(stop more mark num finish seed loop erase build iterate open_ next_ tosort connect park:S)(load:cmd->S)(p:item)n:option(graph@{Set Set Set Set} S nat):=
 let v:=@var S nat in match p,n with
 |Stop,Read=>Some(equation(v 0)(node(load Get)[node stop[];v 1]))
 |More,Read=>Some(equation(v 3)(node(load Get)[node more[v 0;v 1;v 2];v 4]))
 |Own Cell,Get=>Some(equation(v 0)(node mark[node num[v 1;node finish[v 2;v 4;node(load Read)[v 3;v 5]]]]))
 |Own End,Get=>Some(equation(v 1)(node(load Use)[v 0]))
 |Own Boot,Use=>Some(equation(v 0)(node seed[v 1;v 2;node loop[v 5;v 3;v 4]]))
 |Complete,Check=>Some(equation(v 1)(node(load Drain)[v 0;v 2;v 3]))
 |Keep,Drain=>Some(equation(v 0)(node erase[node(load After)[v 1;v 2;v 3;v 4]]))
 |Ack,After=>Some(equation(v 0)(node(load Drain)[v 1;v 2;v 3]))
 |Empty,Drain=>Some(equation(v 0)(node build[v 1;v 2]))
 |Banks,FinishBank=>Some(equation(v 2)(node iterate[v 0;node open_[node next_[v 3;node tosort[v 4;node connect[v 5;node park[v 1;v 6]]]]]]))
 |_,_=>None end.
