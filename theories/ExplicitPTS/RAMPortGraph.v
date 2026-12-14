From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
Import ListNotations.
Set Universe Polymorphism.

(** The root of an agent is its principal port. Its list holds auxiliary
    ports in signature order. A bound name connects its two occurrences. *)
Inductive term (S A:Type):Type:=var(x:A)|node(s:S)(aux:list(term S A)).
Arguments var {S A}. Arguments node {S A}.
Inductive graph (S:Type):Type->Type:=
 | empty {A}:graph S A
 | equation {A}(l r:term S A):graph S A
 | beside {A}(l r:graph S A):graph S A
 | fresh {A}(body:graph S(option A)):graph S A.
Arguments empty {S A}. Arguments equation {S A}. Arguments beside {S A}. Arguments fresh {S A}.
Fixpoint sub_term {S A B}(f:A->term S B)(t:term S A):term S B:=match t with
 |var x=>f x|node s xs=>node s(map(sub_term f)xs)end.
Definition raise {S A}(t:term S A):term S(option A):=sub_term(fun x=>var(Some x))t.
Definition up {S A B}(f:A->term S B)(x:option A):term S(option B):=match x with None=>var None|Some a=>raise(f a)end.
Fixpoint sub_graph {S A B}(f:A->term S B)(g:graph S A):graph S B:=match g in graph _ X return (X->term S B)->graph S B with
 |empty=>fun _=>empty|equation x y=>fun f=>equation(sub_term f x)(sub_term f y)
 |beside l r=>fun f=>beside(sub_graph f l)(sub_graph f r)|fresh h=>fun f=>fresh(sub_graph(up f)h)end f.
Definition lower {S A}(t:term S A)(x:option A):term S A:=match x with Some i=>var i|None=>t end.
Fixpoint names {S A}(t:term S A):list A:=match t with var i=>[i]|node _ xs=>flat_map names xs end.
Definition unbind {A}(xs:list(option A)):=flat_map(fun x=>match x with Some i=>[i]|None=>[]end)xs.
Fixpoint free_names {S A}(g:graph S A):list A:=match g with empty=>[]|equation l r=>names l++names r
 |beside l r=>free_names l++free_names r|fresh h=>unbind(free_names h)end.
Definition occurrences {A}(xs:list(option A)):=length(filter(fun x=>match x with None=>true|_=>false end)xs).
Fixpoint bound_linear {S A}(g:graph S A):Prop:=match g with empty|equation _ _=>True|beside l r=>bound_linear l /\bound_linear r
 |fresh h=>bound_linear h /\occurrences(free_names h)=2 end.
Fixpoint term_arity {S A}(arity:S->nat)(t:term S A):bool:=match t with var _=>true
 |node s xs=>(length xs=?arity s)&&forallb(term_arity arity)xs end.
Fixpoint graph_arity {S A}(arity:S->nat)(g:graph S A):bool:=match g with empty=>true|equation l r=>term_arity arity l&&term_arity arity r
 |beside l r=>graph_arity arity l&&graph_arity arity r|fresh h=>graph_arity arity h end.
Fixpoint agents {S A}(t:term S A):nat:=match t with var _=>0|node _ xs=>1+fold_right Nat.add 0(map agents xs)end.
Fixpoint size {S A}(g:graph S A):nat:=match g with empty=>0|equation l r=>agents l+agents r|beside l r=>size l+size r|fresh h=>size h end.
Definition table S:=S->S->option(graph S nat).
(** The table's first index is a positive symbol, its second a negative
    symbol. The boundary slots are the auxiliaries of the positive agent
    followed by the auxiliaries of the negative agent. *)
Definition rules_well_formed {S}(positive:S->bool)(arity:S->nat)(T:table S)(bound:nat):=forall p n rhs,T p n=Some rhs->
 positive p=true /\positive n=false /\Permutation(free_names rhs)(seq 0(arity p+arity n)) /\bound_linear rhs /\ graph_arity arity rhs=true /\size rhs<=bound.
Definition root_names {S A}(t:term S A):list A:=match t with var x=>[x]|node _ _=>[]end.
Fixpoint root_wires {S A}(g:graph S A):list A:=match g with empty=>[]|equation l r=>root_names l++root_names r
 |beside l r=>root_wires l++root_wires r|fresh h=>unbind(root_wires h)end.
(** An unforwarded internal wire between two equation roots could hide a
    principal-to-principal connection. The scan requires each such bound
    wire to occur at an equation root at most once. *)
Fixpoint exposed {S A}(g:graph S A):Prop:=match g with empty|equation _ _=>True|beside l r=>exposed l /\exposed r
 |fresh h=>exposed h /\ occurrences(root_wires h)<=1 end.
Inductive equivalent {S}:forall {A},graph S A->graph S A->Prop:=
 |same {A}(g:graph S A):equivalent g g
 |back {A}(g h:graph S A):equivalent g h->equivalent h g
 |across {A}(g h j:graph S A):equivalent g h->equivalent h j->equivalent g j
 |components {A}(u v x y:graph S A):equivalent u x->equivalent v y->equivalent(beside u v)(beside x y)
 |under_wire {A}(g h:graph S(option A)):equivalent g h->equivalent(fresh g)(fresh h)
 |swap {A}(x y:term S A):equivalent(equation x y)(equation y x)
 |forward {A}(t:term S A)(g:graph S(option A)):occurrences(free_names g)=1->
 equivalent(fresh(beside(equation(var None)(raise t))g))(sub_graph(lower t)g).
Definition load {S A}(fallback:term S A)(args:list(term S A))(k:nat):term S A:=nth k args fallback.
Definition encounter {S A}(positive:S->bool)(T:table S)(x y:term S A):option(graph S A):=
 match x,y with node l xs,node r ys=>let run:=fun p n aux=>option_map(sub_graph(load x aux))(T p n) in
 match positive l,positive r with true,false=>run l r(xs++ys)|false,true=>run r l(ys++xs)|_,_=>None end|_,_=>None end.
Inductive scan {S}(positive:S->bool)(T:table S):forall {A},graph S A->nat->graph S A->Prop:=
 |no_edges {A}:@scan S positive T A empty 0 empty
 |skip {A}(x y:term S A):encounter positive T x y=None->scan positive T(equation x y)0(equation x y)
 |interact {A}(x y:term S A)g:encounter positive T x y=Some g->scan positive T(equation x y)1 g
 |independent {A}(l r x y:graph S A)i j:scan positive T l i x->scan positive T r j y->scan positive T(beside l r)(i+j)(beside x y)
 |inside {A}(g h:graph S(option A))w:scan positive T g w h->scan positive T(fresh g)w(fresh h).
Inductive round {S}(positive:S->bool)(T:table S){A}:graph S A->nat->graph S A->Prop:=
 |sweep g u v h w:equivalent g u->exposed u->scan positive T u w v->equivalent v h->round positive T g w h.
