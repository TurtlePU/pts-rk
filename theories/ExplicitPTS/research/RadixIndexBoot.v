From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixIndexSocket.
From PTSrk.ExplicitPTS.research Require RadixGroundPorts RadixChoicePresence.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Index.
Context {A:Set}(hole:A).
Local Abbreviation wire:= (term label A).
Local Abbreviation run:=(RadixBackendWire.path pos table).
Record retained:=Keep{program:wire;package:wire;coordinate:wire;rank_bits:wire;original_size:wire;token_count:wire;capacity:wire;tokens:wire;marker:wire;low:wire;high:wire;saved:wire}.
Definition field f n:=rename choice(@RadixChoiceWords.field A f n).
Definition mword bs:=rename choice(@RadixChoiceWords.mw A bs).
Definition store t:=rename choice(@RadixChoiceWords.store A t).
Definition dirs f xs:=rename choice(@RadixChoiceBuild.owners A f xs).
Definition input data f xs:=equation(c Resources[program data;package data;coordinate data;rank_bits data;original_size data;dirs f xs;token_count data;field f 0;
 capacity data;tokens data;marker data;low data;high data;saved data])(c Advance[]).
Definition ledger data f xs:=c Ledger[program data;package data;coordinate data;rank_bits data;original_size data;dirs f xs;token_count data;
 capacity data;tokens data;marker data;low data;high data;saved data].
Definition shelf data f:=c Shelf[program data;package data;coordinate data;rank_bits data;original_size data;token_count data;
 capacity data;tokens data;marker data;low data;high data;saved data;mword(digits f 0)].
Definition indexed data f xs:=let db:=RadixChoicePresence.db f xs in equation(c Indexed[field f(length xs);field f(RadixChoiceBuild.mass xs);store(fst db);store(snd db);shelf data f])(c Next[]).
Lemma choice_table p n:table(choice p)(choice n)=option_map(place choice)(RadixChoicePorts.table p n).
Proof. lazymatch goal with |- _ = ?rhs=>change(option_map(place K)(option_map(place RadixResolvePorts.Old)(option_map(place RadixChoiceLookup.Old)(RadixChoicePorts.table p n)))=rhs)end;
 destruct(RadixChoicePorts.table p n);[cbn[option_map];rewrite !place_twice|];reflexivity. Qed.
Lemma choice_active p n g:RadixChoicePorts.table p n=Some g->table(choice p)(choice n)=Some(place choice g).
Proof. intros E;now rewrite choice_table,E. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Ltac plug o P Q:=pose proof(@RadixBackendWire.transferred _ _ _ _ choice(fun _:A=>o) RadixChoicePorts.pos pos RadixChoicePorts.table table(fun _=>eq_refl)choice_table _ _ _ _ P)as Q;unfold graft in Q;
 cbn[place sub_graph rename sub_term map RadixChoicePorts.c RadixChoicePorts.owner RadixChoiceBuild.loop RadixChoiceBuild.output]in Q;
 repeat rewrite RadixGroundPorts.inert in Q by first[apply RadixGroundPorts.owners|apply RadixGroundPorts.store|apply RadixGroundPorts.mword|apply RadixGroundPorts.rawword].
Lemma zero f(o:wire):1<2^f->run(equation(field f 0)(cc(RadixChoicePorts.Advance false)[o]))(1+2*f)(1+2*f)(equation(cc RadixChoicePorts.Twins[field f 0;mword(digits f 0)])o).
Proof. intros Good;pose proof(@RadixChoiceWords.advance_at A f 0 false(var hole)Good)as P;plug o P Q;exact Q. Qed.
Lemma cast_zero f(o:wire):run(equation(mword(digits f 0))(rc RadixResolvePorts.Cast[o]))(1+2*f)(1+2*f)(equation(rc RadixResolvePorts.Casted[field f 0])o).
Proof. pose proof(@RadixResolveWords.cast A(digits f 0)(var hole))as P;rewrite digits_length in P.
 pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:A=>o)RadixResolvePorts.pos pos RadixResolvePorts.table table(fun _=>eq_refl)original _ _ _ _ P)as Q;
 unfold graft in Q;cbn[place sub_graph rename sub_term map RadixResolvePorts.c]in Q;rewrite !RadixGroundPorts.inert in Q by apply RadixGroundPorts.word.
 assert(E:forall bs,rename K(@RadixResolveWords.word A RadixResolvePorts.Mem bs)=mword bs).
 { induction bs;[reflexivity|change(node(K(RadixResolvePorts.digit RadixResolvePorts.Mem a))[rename K(@RadixResolveWords.word A RadixResolvePorts.Mem bs)]=node(K(RadixResolvePorts.digit RadixResolvePorts.Mem a))[mword bs]);now rewrite IHbs]. }
 assert(R:forall bs,rename K(@RadixResolveWords.word A RadixResolvePorts.Field bs)=rename choice(@RadixChoiceWords.rawword A RadixChoicePorts.Field bs)).
 { induction bs;[reflexivity|change(node(K(RadixResolvePorts.digit RadixResolvePorts.Field a))[rename K(@RadixResolveWords.word A RadixResolvePorts.Field bs)]=node(K(RadixResolvePorts.digit RadixResolvePorts.Field a))[rename choice(@RadixChoiceWords.rawword A RadixChoicePorts.Field bs)]);now rewrite IHbs]. }
 rewrite E,R in Q;exact Q. Qed.
Theorem build data f xs:Forall(RadixChoiceBuild.width_ok f)xs->length xs<2^f->RadixChoiceBuild.mass xs<2^f->1<2^f->
 exists d, run(input data f xs)d d(indexed data f xs) /\RadixChoiceIndex.valid f(RadixChoicePresence.db f xs) /\
 d<=(16*f+20)*RadixChoiceBuild.mass xs+(5*f+13)*length xs+6*f+10.
Proof. intros W I J F;set(led:=ledger data f xs);set(g:=mword(digits f 0));set(sf:=shelf data f);set(cont:=c Return[sf]).
 pose proof(@zero f(c First[led])F)as Z1;pose proof(@zero f(c Second[g;led])F)as Z2;pose proof(cast_zero f(c Converted[field f 0;g;led]))as Z3.
 destruct(@RadixChoiceBuild.build A f xs W 0 0 RadixChoicePresence.empty(var hole)I J(RadixChoicePresence.empty_valid f))as[d[P[V D]]].
 plug cont P G;exists(1+((1+2*f)+(1+((1+2*f)+(1+((1+2*f)+(1+(1+(d+1))))))))).
 split;[step1;eapply RadixBackendWire.link;[exact Z1|];step1;eapply RadixBackendWire.link;[exact Z2|];step1;eapply RadixBackendWire.link;[exact Z3|];step1;step1;eapply RadixBackendWire.link;[exact G|fire]|split;[exact V|lia]]. Qed.
End Index.
Print Assumptions build.
