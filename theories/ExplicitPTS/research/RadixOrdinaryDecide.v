From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryStage RadixOrdinaryExpr RadixOrdinaryPoint RadixOrdinaryReduce RadixOrdinaryMaterial RadixOrdinaryJob RadixRAMContract RadixRAMArithmetic.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=Final|Clear|Literal|Displace|Apply|Count|After(ord:comparison)|ArgOrder|Field(grow:bool)|Push(b:bool)|Made|GoShift|GoBeta|FastLeft|FastRight|EqDone|PiTask|CheckPi.
Inductive label:Set:=K(s:RadixOrdinaryStage.label)|C(c:ctl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition office s:=K(RadixOrdinaryStage.E(RadixOrdinaryExpr.K s)).
Definition reduce s:=office(RadixOrdinaryPoint.K s).
Definition ct s:=reduce(RadixOrdinaryReduce.native s).
Definition mem s:=office(RadixOrdinaryPoint.tr s).
Definition hd h:=office(RadixOrdinaryPoint.hd h).
Definition ar s:=office(RadixOrdinaryPoint.ar(RadixRAMArithmetic.New s)).
Definition mat s:=reduce(RadixOrdinaryReduce.mat s).
Definition recp s:=mat(RadixOrdinaryMaterial.Recipe s).
Definition nm s:=K(RadixOrdinaryStage.E(RadixOrdinaryExpr.C s)).
Definition gc s:=reduce(RadixOrdinaryReduce.C s).
Definition ord s:=K(RadixOrdinaryStage.J s).
Definition pos k:=match k with K s=>RadixOrdinaryStage.pos s|C Literal|C Displace|C Apply|C Made|C PiTask=>true|_=>false end.
Definition aux k:=match k with K s=>RadixOrdinaryStage.aux s|C Literal|C CheckPi=>0|C Displace|C(Field _)|C(Push _)|C Made=>1|C Apply|C Clear=>2|C Final|C FastLeft|C FastRight=>3|C EqDone=>2|C GoShift=>4|C GoBeta|C ArgOrder|C Count=>5|C(After _)=>7|C PiTask=>6 end.
Definition v:=@var label nat.
Definition digit {U:Set} b x:=@node label U(hd(Digit b))[x].
Definition nilw {U:Set}:=@node label U(hd E)[].
Definition high (grow:bool){U:Set}:term label U:=if grow then digit false(digit false(digit false(digit false(digit false nilw))))else nilw.
Definition clean {U:Set} a b:=@c U Clear[a;b].
Fixpoint release {U:Set}(xs:list(term label U))(a b:term label U):term label U*term label U:=match xs with []=>(a,b)|x::ys=>let '(l,r):=release ys a b in(x,clean l r)end.
Definition clear {U:Set} xs(a b:term label U):=let '(l,r):=release xs a b in equation l r.
Definition checked {U:Set} yes t:=@node label U(ct(RadixRAMContract.New(RadixRAMContract.Checked yes)))[t].
Definition out {U:Set} yes synth t z(o:term label U):=equation(node(ord(RadixOrdinaryJob.Answer yes))[synth;t;z])o.
Definition slow {U:Set} mode sr sn sl dr dn dl synth final extras:=clear(extras++[sn;dn])sl(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[dl;@c U Count[mode;sr;dr;synth;final]]).
Definition fast {U:Set} extras sr sn sl dr dn dl synth final:=clear(extras++[sr;sl;dr;dl])sn(@c U FastLeft[dn;synth;final]).
Inductive mode:Set:=Exact|Identity|ProductTest|Lifting|Substitution.
Definition select (m:mode) cl:graph label nat:=
 let k:=match m with Lifting=>1|Substitution=>3|_=>0 end in
 let s:=fun i=>v(k+i)in let final:=c Final[s 1;s 2;s 9]in
 match m with Exact=>slow(c Literal[])(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 0)final[]
 |Identity=>fast[](s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 0)final
 |ProductTest=>clear[s 3;s 5;s 7;s 8](c PiTask[s 4;s 6;s 0;s 1;s 2;s 9])(c CheckPi[])
 |Lifting=>if cl:bool then fast[v 0](s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 0)final else slow(c Displace[v 0])(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 0)final[]
 |Substitution=>slow(c Apply[v 0;v 2])(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 0)final[v 1]end.
Definition mode_view c:=match c with RadixOrdinaryStage.Same=>Some Exact|RadixOrdinaryStage.Fast=>Some Identity|RadixOrdinaryStage.CitedProduct=>Some ProductTest|RadixOrdinaryStage.Shift=>Some Lifting|RadixOrdinaryStage.Beta=>Some Substitution|_=>None end.
Definition header m:=K(RadixOrdinaryStage.C(match m with Exact=>RadixOrdinaryStage.Same|Identity=>RadixOrdinaryStage.Fast|ProductTest=>RadixOrdinaryStage.CitedProduct|Lifting=>RadixOrdinaryStage.Shift|Substitution=>RadixOrdinaryStage.Beta end)).
Definition extra p n:=match p,n with RadixOrdinaryStage.C p,RadixOrdinaryStage.C(RadixOrdinaryStage.Sized b)=>option_map(fun m=>select m b)(mode_view p)|_,_=>None end.
Definition enter_shift {U:Set} j sr dr t(o:term label U):=equation sr(node(mat RadixOrdinaryMaterial.Make)[t;node(gc RadixOrdinaryReduce.Shift)[dr;j;o]]).
Definition enter_beta {U:Set} j sr a dr t(o:term label U):=equation sr(node(mat RadixOrdinaryMaterial.Make)[t;node(gc RadixOrdinaryReduce.Arg)[a;dr;j;o]]).
Definition wheneq k:=match k with Eq=>true|_=>false end.
Definition aftercheck (m:ctl) (k:comparison):option(graph label nat):=match m with
 |Literal=>Some(if wheneq k then clear[v 1;v 2](v 0)(c(Field false)[c GoShift[v 3;v 4;v 5;v 6]])else clear[v 0;v 1;v 2;v 3;v 4](checked false(v 5))(v 6))
 |Displace=>Some(if wheneq k then clear[v 1;v 2;v 3](v 0)(c(Field true)[c GoShift[v 4;v 5;v 6;v 7]])else clear[v 0;v 1;v 2;v 3;v 4;v 5](checked false(v 6))(v 7))
 |Apply=>Some(match k with Gt=>clear[v 0;v 1;v 2;v 3;v 4;v 5;v 6](checked false(v 7))(v 8)
 |Eq|Lt=>clear[v 2;v 3](v 1)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[v 4;c ArgOrder[v 5;v 0;v 6;v 7;v 8]])end)
 |_=>None end.
Definition own p n:=match p,n with _,After k=>aftercheck p k|Made,Push b=>Some(equation(c Made[digit b(v 0)])(v 1))
 |Made,GoShift=>Some(enter_shift(v 0)(v 1)(v 2)(v 3)(v 4))|Made,GoBeta=>Some(enter_beta(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))|_,_=>None end.
Inductive event:Set:=D(h:NetWords.head)|Ar(b:bool)(k:comparison)|Recipe(r:RadixOrdinaryMaterial.form)|Single|Pair|Checked(b:bool).
Definition point_event e:=match e with RadixOrdinaryPoint.D h=>Some(D h)|RadixOrdinaryPoint.Ar b k=>Some(Ar b k)|_=>None end.
Definition misc s:=match s with RadixOrdinaryReduce.K(RadixOrdinaryMaterial.C(RadixOrdinaryMaterial.Recipe r))=>Some(Recipe r)
 |RadixOrdinaryReduce.K(RadixOrdinaryMaterial.K(RadixRAMContract.New(RadixRAMContract.Checked b)))=>Some(Checked b)|_=>None end.
Definition native_event s:=match misc s with Some e=>Some e|None=>match RadixOrdinaryPoint.detect s with Some e=>point_event e|_=>None end end.
Definition detect s:=match s with RadixOrdinaryStage.E(RadixOrdinaryExpr.K(RadixOrdinaryPoint.K r))=>native_event r|RadixOrdinaryStage.E(RadixOrdinaryExpr.C RadixOrdinaryExpr.Single)=>Some Single|RadixOrdinaryStage.E(RadixOrdinaryExpr.C RadixOrdinaryExpr.Both)=>Some Pair|_=>None end.
Definition head e:=match e with D h=>hd h|Ar b k=>ar(RadixRAMArithmetic.Returned b k)|Recipe r=>recp r|Single=>nm RadixOrdinaryExpr.Single|Pair=>nm RadixOrdinaryExpr.Both|Checked b=>ct(RadixRAMContract.New(RadixRAMContract.Checked b))end.
Definition fresh e n:option(graph label nat):=match e,n with
 |D NetWords.E,Clear=>Some(equation(v 0)(v 1))|D(Digit _),Clear|Single,Clear|Recipe RadixOrdinaryMaterial.Leaf,Clear|Recipe RadixOrdinaryMaterial.Sentinel,Clear=>Some(equation(v 0)(clean(v 1)(v 2)))|Pair,Clear|Recipe RadixOrdinaryMaterial.Product,Clear=>Some(clear[v 0;v 1](v 2)(v 3))
 |D NetWords.E,Field g=>Some(equation(c Made[high g])(v 0))|D(Digit b),Field g=>Some(equation(v 0)(c(Field g)[c(Push(g && b))[v 1]]))
 |Checked b,Final=>Some(out b(v 0)(v 1)(v 2)(v 3))
 |Single,FastLeft=>Some(equation(v 1)(c FastRight[v 0;v 2;v 3]))
 |Single,FastRight=>Some(equation(v 1)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[v 0;c EqDone[v 2;v 3]]))
 |Ar _ k,EqDone=>Some(clear[v 0;v 1;v 2](checked(wheneq k)(v 3))(v 4))
 |Ar _ k,Count=>Some(equation(v 3)(c(After k)[v 0;v 1;v 2;v 4;v 5;v 6;v 7]))
 |Ar _ k,ArgOrder=>Some(match k with Gt=>clear[v 4;v 2](v 0)(c(Field false)[c GoBeta[v 3;node(recp RadixOrdinaryMaterial.Sentinel)[v 1];v 5;v 6;v 7]])
 |Eq|Lt=>clear[v 1;v 2](v 0)(c(Field false)[c GoBeta[v 3;v 4;v 5;v 6;v 7]])end)
 |_,_=>None end.
Definition table p n:=match p,n with K x,K y=>match RadixOrdinaryStage.table x y with Some g=>Some(place K g)|None=>extra x y end
 |K x,C n=>match detect x with Some e=>fresh e n|_=>None end|C p,C n=>own p n|_,_=>None end.
Lemma older p n g:RadixOrdinaryStage.table p n=Some g->table(K p)(K n)=Some(place K g).
Proof. intro H;unfold table;now rewrite H. Qed.
Lemma misc_exact s e:misc s=Some e->head e=reduce s.
Proof. unfold misc;intro E;repeat match type of E with context[match ?z with _=>_ end]=>is_var z;destruct z;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma known s e:native_event s=Some e->head e=reduce s.
Proof. unfold native_event;destruct(misc s)as[g|]eqn:M;[intros H;injection H as <-;apply misc_exact,M|].
 destruct(RadixOrdinaryPoint.detect s)as[g|]eqn:F;try discriminate;pose proof(RadixOrdinaryPoint.exact_event _ F)as G;
 change(reduce s)with(office(RadixOrdinaryPoint.K s));rewrite <-G;destruct g;try discriminate;intros H;now injection H as <-. Qed.
Lemma detected s e:detect s=Some e->head e=K s.
Proof. unfold detect;destruct s as[[[r|r]|c]|d|c];try discriminate;[apply known|destruct c;try discriminate;intros H;now injection H as <-]. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?32)|None=>true end.
Lemma own_ok p n:test(C p)(C n)(own p n)=true. Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:comparison|-_=>destruct k end;reflexivity. Qed.
Lemma prior_ok e n:test(head e)(C n)(fresh e n)=true. Proof. destruct e,n;try reflexivity;try destruct h;try destruct r;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:comparison|-_=>destruct k end;reflexivity. Qed.
Lemma select_ok m b:test(header m)(K(RadixOrdinaryStage.C(RadixOrdinaryStage.Sized b)))(Some(select m b))=true. Proof. destruct m,b;reflexivity. Qed.
Lemma mode_exact m k:mode_view k=Some m->header m=K(RadixOrdinaryStage.C k). Proof. destruct k;try discriminate;intros H;now injection H as <-. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=32.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma extra_ok p n g:extra p n=Some g->pos(K p)=true /\pos(K n)=false /\Permutation.Permutation(free_names g)(seq 0(aux(K p)+aux(K n))) /\bound_linear g /\graph_arity aux g=true /\size g<=32.
Proof. unfold extra;destruct p as[p|p|k],n as[n|n|n];try discriminate;destruct n;try discriminate;destruct(mode_view k)as[m|]eqn:X;try discriminate;intros H;injection H as <-;rewrite <-(mode_exact _ X);apply(@tested _ _ _ _ (select_ok m target_closed) eq_refl). Qed.
Theorem signature:rules_well_formed pos aux table 32.
Proof. intros[p|p][n|n]g Eq;try discriminate.
 - change(match RadixOrdinaryStage.table p n with Some z=>Some(place K z)|None=>extra p n end=Some g)in Eq;destruct(RadixOrdinaryStage.table p n)as[z|]eqn:S;[injection Eq as <-;destruct(@embedded _ _ K RadixOrdinaryStage.pos pos RadixOrdinaryStage.aux aux RadixOrdinaryStage.table 20 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryStage.signature S)as[A[B[D0[F[G Z]]]]];repeat split;auto;lia|exact(extra_ok _ _ Eq)].
 - change(match detect p with Some e=>fresh e n|_=>None end=Some g)in Eq;destruct(detect p)as[e|]eqn:S;try discriminate;rewrite <-(detected _ S);apply(@tested _ _ _ _ (prior_ok e n)Eq).
 - apply(@tested _ _ _ _ (own_ok p n)Eq). Qed.
Print Assumptions signature.
