From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetCircuitSymbols PRAMCircuitRules PRAMCodeTag PRAMCompileAlphabet PRAMCompileSupport
 PRAMPortSignature RAMPortGraph RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Inductive shared:=datum(h:NetWords.head)|opcode(o:PRAMCircuitRules.op).
Definition builtin s:=match s with datum h=>Tag(PRAMCodeTag.Data h)|opcode o=>Tag(PRAMCodeTag.Code o)end.
Definition decode c:=match c with Tag(PRAMCodeTag.Data h)=>Some(datum h)|Tag(PRAMCodeTag.Code o)=>Some(opcode o)|_=>None end.
Definition arity s:=match s with datum h=>NetWords.arity h|opcode o=>NetCircuitSymbols.code_ports o end.
Lemma decode_builtin s:decode(builtin s)=Some s. Proof. now destruct s. Qed.
Lemma decode_is c s:decode c=Some s->c=builtin s. Proof. destruct c as [x| | ];[destruct x| | ];try discriminate;intros E;inversion E;reflexivity. Qed.
Inductive symbol(G:Set):=host(g:G)|private(c:PRAMCompileAlphabet.symbol).
Arguments host {G} _. Arguments private {G} _.
Section Join.
Context {G:Set}.
Variable send:shared->G.
Variable read:G->option shared.
Hypotheses (decode_send:forall s,read(send s)=Some s)(read_exact:forall g s,read g=Some s->g=send s).
Definition compile c:symbol G:=match decode c with Some s=>host(send s)|None=>private c end.
Definition compiler_side s:=match s with host g=>option_map builtin(read g)|private c=>match decode c with Some _=>None|None=>Some c end end.
Lemma same_side c:compiler_side(compile c)=Some c.
Proof. unfold compile;destruct(decode c)as [s|]eqn:H;cbn [compiler_side];[rewrite decode_send;now rewrite(decode_is _ _ H)|now rewrite H]. Qed.
Lemma side_from s c:compiler_side s=Some c->s=compile c.
Proof. destruct s as [g|k];cbn [compiler_side];[destruct(read g)as [x|]eqn:R|destruct(decode k)as [x|]eqn:R];try discriminate;
 intros E;inversion E;subst;unfold compile;[rewrite decode_builtin;now rewrite(read_exact _ _ R)|now rewrite R]. Qed.
Variable pol:G->bool. Variable aux:G->nat.
Hypotheses (shared_p:forall s,pol(send s)=true)(shared_a:forall s,aux(send s)=arity s).
Definition positive s:=match s with host g=>pol g|private k=>PRAMCompileAlphabet.positive k end.
Definition ports s:=match s with host g=>aux g|private k=>PRAMCompileAlphabet.aux k end.
Lemma compile_pol c:positive(compile c)=PRAMCompileAlphabet.positive c.
Proof. unfold compile;destruct(decode c)as [s|]eqn:H;[rewrite(decode_is _ _ H);cbn [positive];rewrite shared_p;now destruct s|reflexivity]. Qed.
Lemma compile_aux c:ports(compile c)=PRAMCompileAlphabet.aux c.
Proof. unfold compile;destruct(decode c)as [s|]eqn:H;[rewrite(decode_is _ _ H);cbn [ports];rewrite shared_a;now destruct s|reflexivity]. Qed.
Variable T:G->G->option(graph@{Set Set Set Set} G nat).
Definition table(p n:symbol G):option(graph(symbol G)nat):=match n with
 |host y=>match p with host x=>option_map(place host)(T x y)|_=>None end
 |private y=>match decode y,compiler_side p with None,Some x=>option_map(place compile)(PRAMCompileAlphabet.table x y)|_,_=>None end end.
Lemma host_rule p n:table(host p)(host n)=option_map(place host)(T p n). Proof. reflexivity. Qed.
Variable bound:nat. Hypothesis signature:rules_well_formed pol aux T bound.
Lemma inactive p s:T p(send s)=None.
Proof. destruct(T p(send s))eqn:C;[|reflexivity];destruct(signature _ _ _ C)as [_ [N _]];rewrite shared_p in N;discriminate. Qed.
Lemma inactive_code p s:PRAMCompileAlphabet.table p(builtin s)=None.
Proof. destruct(PRAMCompileAlphabet.table p(builtin s))eqn:C;[|reflexivity];destruct(PRAMCompileAlphabet.signature _ _ _ C)as [_ [N _]];destruct s;discriminate. Qed.
Lemma compiler_unguarded (off:forall p s,T p(send s)=None) p n:table(compile p)(compile n)=option_map(place compile)(PRAMCompileAlphabet.table p n).
Proof. unfold compile at 2;destruct(decode n)as [s|]eqn:N.
 - rewrite(decode_is _ _ N),inactive_code;unfold compile;destruct(decode p)as [u|];cbn [table option_map];[now rewrite off|reflexivity].
 - cbn [table];now rewrite N,same_side. Qed.
Lemma compiler_rule p n:table(compile p)(compile n)=option_map(place compile)(PRAMCompileAlphabet.table p n).
Proof. apply compiler_unguarded,inactive. Qed.
Definition budget:=bound+PRAMCompileAlphabet.limit.
Lemma inside_result p n t:T p n=Some t->
 positive(host p)=true /\positive(host n)=false /\Permutation(free_names(place host t))(seq 0(ports(host p)+ports(host n))) /\
 bound_linear(place host t) /\graph_arity ports(place host t)=true /\size(place host t)<=budget.
Proof. intro M;destruct(embedded host pol positive aux ports T bound p n t(fun _=>eq_refl)(fun _=>eq_refl)signature M)as [P[N[W[B[A Size]]]]];
 split;[exact P|split;[exact N|split;[exact W|split;[exact B|split;[exact A|unfold budget;lia]]]]]. Qed.
Lemma compile_result p n t:PRAMCompileAlphabet.table p n=Some t->
 positive(compile p)=true /\positive(compile n)=false /\Permutation(free_names(place compile t))(seq 0(ports(compile p)+ports(compile n))) /\
 bound_linear(place compile t) /\graph_arity ports(place compile t)=true /\size(place compile t)<=budget.
Proof. intro M;destruct(embedded compile _ _ _ _ _ _ _ _ _ compile_pol compile_aux PRAMCompileAlphabet.signature M)as [P[N[W[B[A Size]]]]];
 split;[exact P|split;[exact N|split;[exact W|split;[exact B|split;[exact A|unfold budget;lia]]]]]. Qed.
Theorem rules:rules_well_formed positive ports table budget.
Proof. intros p n rhs;destruct n as [y|k].
 - destruct p as [x|x];[|discriminate];rewrite host_rule;destruct(T x y)eqn:C;[|discriminate];intro M;inversion M;subst;now apply inside_result.
 - unfold table;destruct(decode k)eqn:K;[discriminate|];destruct(compiler_side p)as [b|]eqn:P;[|discriminate];
   destruct(PRAMCompileAlphabet.table b k)eqn:C;[|discriminate];intro M;inversion M;subst;rewrite(side_from _ _ P);
   replace(private k)with(compile k)by(unfold compile;now rewrite K);now apply compile_result. Qed.
Definition labels gs:=map host gs++map compile PRAMCompileSupport.symbols.
Theorem finite gs:(forall p n t,T p n=Some t->In p gs /\In n gs)->forall p n rhs,table p n=Some rhs->In p(labels gs) /\In n(labels gs).
Proof. intros F p [y|k] rhs.
 - destruct p as [x|x];[|discriminate];rewrite host_rule;destruct(T x y)eqn:C;[|discriminate];intros _;destruct(F _ _ _ C);
   split;apply in_or_app;left;apply in_map;assumption.
 - unfold table;destruct(decode k)eqn:K;[discriminate|];destruct(compiler_side p)as [b|]eqn:P;[|discriminate];
   destruct(PRAMCompileAlphabet.table b k)eqn:C;[|discriminate];intros _;destruct(PRAMCompileSupport.used _ _ _ C);rewrite(side_from _ _ P);
   replace(private k)with(compile k)by(unfold compile;now rewrite K);split;apply in_or_app;right;apply in_map;assumption.
Qed.
End Join.
