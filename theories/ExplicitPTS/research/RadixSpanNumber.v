From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortInjection RAMPortGraft
 PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixInternNumber RadixInternScan RadixInternPorts RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module N:=RadixInternNumber.
Module S:=RadixInternScan.
Module P:=RadixInternPorts.
Module W:=RadixBackendWire.
(** This front end leaves the final counter attached to the reversed tape.
    It is the exclusive endpoint of the rightmost token. *)
Inductive cmd:Set:=Walk|Save|Counted|First|Second(b:bool)|Numbered.
Inductive label:Set:=K(s:N.label)|C(s:cmd).
Definition pos k:=match k with K s=>N.pos s|C Numbered=>true|_=>false end.
Definition aux k:=match k with K s=>N.aux s|C Walk=>3|C Save=>4|C Numbered=>2|_=>5 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K(N.K(S.K s)))xs.
Definition sc {A:Set} s(xs:list(term label A)):=node(K(N.K(S.C s)))xs.
Definition nc {A:Set} s(xs:list(term label A)):=node(K(N.C s))xs.
Definition v:=@var label nat.
Definition walk {A:Set} xs count tape(o:term label A):=equation xs(c Walk[count;tape;o]).
Definition table(p n:label):option(graph label nat):=match n,p with
 |K n,K p=>option_map(place K)(N.table p n)
 |C Walk,K(N.K(S.C S.Nil))=>Some(equation(c Numbered[v 1;v 0])(v 2))
 |C Walk,K(N.K(S.C S.Cons))=>Some(equation(v 2)(k P.Copy[c Save[v 0;v 1;v 3;v 4]]))
 |C Save,K(N.K(S.K P.Twins))=>Some(equation(v 0)(nc N.Count[c Counted[v 2;v 1;v 3;v 4;v 5]]))
 |C Counted,K(N.C N.Counted)=>Some(equation(v 1)(c First[v 2;v 0;v 3;v 4;v 5]))
 |C First,K(N.K(S.K(P.Bit b)))=>Some(equation(v 0)(c(Second b)[v 1;v 2;v 3;v 4;v 5]))
 |C(Second a),K(N.K(S.K(P.Bit b)))=>Some(walk(v 3)(v 2)(sc(S.Cell(a&&b))[k(P.Bit a)[k(P.Bit b)[v 0]];v 1;v 4])(v 5))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(N.table p n). Proof. reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?6)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[[[p|p]|p]|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 6.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(N.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   eapply embedded;[exact(fun _=>eq_refl)|exact(fun _=>eq_refl)|apply N.signature|exact R].
 - pose proof(local(K p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L M] V] B] A] Z];repeat split;auto using conservation,internal_ok.
 - discriminate.
 - destruct n;discriminate.
Qed.
Definition word {A:Set} bs:=rename K(@N.word A bs).
Definition words {A:Set} xs:=rename K(@N.words A xs).
Definition tape {A:Set} xs:=rename K(@N.tape A xs).
Lemma ground {A B:Set} bs(f:A->term label B):sub_term f(rename K(@N.word A bs))=word bs.
Proof. induction bs;[reflexivity|change(k(P.Bit a)[sub_term f(rename K(N.word bs))]=k(P.Bit a)[word bs]);now rewrite IHbs]. Qed.
Lemma copy {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(k P.Copy[o]))(1+2*length bs)(1+2*length bs)(equation(k P.Twins[word bs;word bs])o).
Proof. pose proof(@N.copy unit bs(var tt))as P0;pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)N.pos pos N.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as R.
 cbn[graft place N.k rename sub_graph sub_term map]in R;now rewrite !ground in R. Qed.
Lemma count {A:Set} bs(o:term label A):exists d,W.path pos table(equation(word bs)(nc N.Count[o]))d d(equation(nc N.Counted[word(N.inc bs)])o)/\d<=2*length bs+1.
Proof. destruct(@N.count unit bs(var tt))as[d[P0 D]];exists d;split;[|exact D];pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)N.pos pos N.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as R.
 cbn[graft place N.c rename sub_graph sub_term map]in R;now rewrite !ground in R. Qed.
Definition start {A:Set} f p xs acc(o:term label A):=walk(words xs)(word(digits f p))(tape acc)o.
Definition finish {A:Set} f p done_(o:term label A):=equation(c Numbered[tape done_;word(digits f p)])o.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Theorem number {A:Set} f xs:Forall(fun x:list bool=>2<=length x)xs->forall p acc(o:term label A),
 p+length xs<2^f->exists d,W.path pos table(start f p xs acc o)d d(finish f(p+length xs)(N.reverse_words f p xs acc)o) /\ d<=(4*f+7)*length xs+1.
Proof. induction 1 as[|a xs L All IH];intros p acc o Cap.
 - rewrite Nat.add_0_r;exists 1;split;[fire|cbn;lia].
 - destruct a as[|a[|b tail]];cbn[length]in L;try lia.
   destruct(IH(S p)(N.row f p(a::b::tail)::acc)o ltac:(cbn[length]in Cap;lia))as[d[Run D]].
   destruct(@count A(digits f p)(c Counted[word(a::b::tail);word(digits f p);words xs;tape acc;o]))as[e[Go E]].
   rewrite N.inc_digits in Go by(cbn[length]in Cap;lia).
   replace(p+length((a::b::tail)::xs))with(S p+length xs)by(cbn;lia).
   eexists;split.
   + step1;eapply W.link;[apply copy|];step1;eapply W.link;[exact Go|];step1;destruct a,b. all:step1;eapply W.link;[fire|exact Run].
   + rewrite digits_length in E|-*;cbn[length];rewrite Nat.mul_succ_r;lia.
Qed.
Print Assumptions number.
Print Assumptions signature.
