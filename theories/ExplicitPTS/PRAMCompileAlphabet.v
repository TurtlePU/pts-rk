From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortSymbols NetCircuitSymbols NetDispatcher NetDispatchCompiled NetDispatchSites
 PRAMCircuitRules PRAMPortDispatch PRAMPortDispatchTable PRAMCodeTag PRAMPortData PRAMPortSignature RAMPortGraph RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Inductive symbol:=Tag(s:PRAMCodeTag.symbol)|Pulse|Desk(k:NetDispatchCompiled.stage)(q:NetDispatchSites.name).
Definition compiler s:=match s with PRAMPortDispatch.Data h=>Tag(PRAMCodeTag.Data h)|PRAMPortDispatch.CodeReady=>Tag Ready
 |PRAMPortDispatch.Pulse=>Pulse|PRAMPortDispatch.Desk k q=>Desk k q end.
Definition source p:=match p with Tag(PRAMCodeTag.Data h)=>Some(PRAMPortDispatch.Data h)|Tag Ready=>Some PRAMPortDispatch.CodeReady
 |Pulse=>Some PRAMPortDispatch.Pulse|Desk k q=>Some(PRAMPortDispatch.Desk k q)|_=>None end.
Definition positive s:=match s with Tag x=>PRAMCodeTag.positive x|Pulse=>true|Desk _ _=>false end.
Definition aux s:=match s with Tag x=>PRAMCodeTag.aux x|Pulse=>0|Desk k q=>PRAMPortDispatch.aux(PRAMPortDispatch.Desk k q)end.
Definition table(p n:symbol):option(graph symbol nat):=match n with Desk k q=>match source p with
 |Some b=>option_map(place compiler)(PRAMPortDispatch.table b(PRAMPortDispatch.Desk k q))|None=>None end
 |Tag h=>match p with Tag g=>option_map(place Tag)(PRAMCodeTag.table g h)|_=>None end|Pulse=>None end.
Lemma tag_polar s:positive(Tag s)=PRAMCodeTag.positive s. Proof. reflexivity. Qed.
Lemma tag_arity s:aux(Tag s)=PRAMCodeTag.aux s. Proof. reflexivity. Qed.
Lemma tag_rule x y:table(Tag x)(Tag y)=option_map(place Tag)(PRAMCodeTag.table x y). Proof. reflexivity. Qed.
Lemma compiler_polar s:positive(compiler s)=PRAMPortDispatch.positive s. Proof. now destruct s. Qed.
Lemma compiler_arity s:aux(compiler s)=PRAMPortDispatch.aux s. Proof. now destruct s. Qed.
Lemma source_same s:source(compiler s)=Some s. Proof. now destruct s. Qed.
Lemma source_in p v:source p=Some v->p=compiler v.
Proof. destruct p;try destruct s;cbn [source];intro H;try discriminate;inversion H;reflexivity. Qed.
Lemma compiler_rule x y:table(compiler x)(compiler y)=option_map(place compiler)(PRAMPortDispatch.table x y).
Proof. destruct x,y;try destruct h;try destruct h0;try destruct b;reflexivity. Qed.
Definition limit:=PRAMPortDispatchTable.bound+4.
Local Opaque PRAMPortDispatchTable.bound.
Lemma from_compiler p n g:PRAMPortDispatch.table p n=Some g->
 positive(compiler p)=true /\positive(compiler n)=false /\Permutation(free_names(place compiler g))(seq 0(aux(compiler p)+aux(compiler n))) /\
 bound_linear(place compiler g) /\graph_arity aux(place compiler g)=true /\size(place compiler g)<=limit.
Proof. intro R;destruct(embedded compiler _ _ _ _ _ _ _ _ _ compiler_polar compiler_arity PRAMPortDispatchTable.signature R)as [P[N[W[B[A Size]]]]];
 split;[exact P|split;[exact N|split;[exact W|split;[exact B|split;[exact A|unfold limit;lia]]]]]. Qed.
Lemma from_tag p n g:PRAMCodeTag.table p n=Some g->
 positive(Tag p)=true /\positive(Tag n)=false /\Permutation(free_names(place Tag g))(seq 0(aux(Tag p)+aux(Tag n))) /\
 bound_linear(place Tag g) /\graph_arity aux(place Tag g)=true /\size(place Tag g)<=limit.
Proof. intro R;destruct(embedded Tag _ _ _ _ _ _ _ _ _ tag_polar tag_arity PRAMCodeTag.signature R)as [P[N[W[B[A Size]]]]];
 split;[exact P|split;[exact N|split;[exact W|split;[exact B|split;[exact A|unfold limit;lia]]]]]. Qed.
Theorem signature:rules_well_formed positive aux table limit.
Proof. intros p n rhs;destruct n as [h| |k q].
 - destruct p as [g| | ];[|discriminate|discriminate];rewrite tag_rule;destruct(PRAMCodeTag.table g h)as [v|]eqn:R;try discriminate;intro E;inversion E;subst;now apply from_tag.
 - discriminate.
 - unfold table;destruct(source p)as [b|]eqn:C;[|discriminate];destruct(PRAMPortDispatch.table b(PRAMPortDispatch.Desk k q))as [v|]eqn:R;try discriminate;
   intro E;inversion E;subst;rewrite(source_in _ _ C);exact(from_compiler _ _ _ R).
Qed.
Lemma data_renamed {S T:Set}(i:S->T)(D:head->S){A:Set}(f:nat->RAMPortGraph.term S A)t:
 rename i(datum D f t)=datum(fun h=>i(D h))(fun j=>rename i(f j))t.
Proof. induction t;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition cast s:=match s with PRAMCodeTag.Data h=>NetCircuitSymbols.Native(NetPortSymbols.Data h)
 |PRAMCodeTag.Code op=>NetCircuitSymbols.Code op|_=>NetCircuitSymbols.Native(NetPortSymbols.Data E) end.
Lemma datum_matches {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)t:
 rename cast(PRAMCodeTag.raw f t)=NetCircuitSymbols.datum(fun j=>rename cast(f j))t.
Proof. induction t;unfold PRAMCodeTag.raw in *;cbn [rename PRAMPortData.datum NetCircuitSymbols.datum map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Theorem typed_program {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)p:
 rename cast(PRAMCodeTag.program f p)=NetCircuitSymbols.program(fun j=>rename cast(f j))p.
Proof. induction p as [g| | ];cbn [PRAMCodeTag.program NetCircuitSymbols.program rename map];rewrite ?IHp1,?IHp2;try reflexivity;
 destruct g;cbn [map];rewrite ?datum_matches;reflexivity. Qed.
