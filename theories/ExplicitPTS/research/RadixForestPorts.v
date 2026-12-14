From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBundleHost RadixGroupCollect RadixMoveTrie RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Empty|Owners|Dir|Walk|After|Header1|Header2|Header3|Append|PutBack|Joined|Resume|Done.
Inductive label:Set:=Bundle(s:RadixBundleHost.label)|C(s:cmd).
Definition pos k:=match k with Bundle s=>RadixBundleHost.pos s|C Empty|C Owners|C Dir|C Joined|C Done=>true|_=>false end.
Definition aux k:=match k with Bundle s=>RadixBundleHost.aux s|C Empty=>0|C Owners|C Dir|C After=>4|C Walk|C Resume=>7
 |C Header1=>8|C Header2=>9|C Header3=>10|C Append|C PutBack=>2|C Joined=>1|C Done=>6 end.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition b {A:Set} s(xs:list(term label A)):=node(Bundle s)xs.
Definition g {A:Set} s(xs:list(term label A)):=b(RadixBundleHost.Groups(RadixGroupCollect.C s))xs.
Definition data {A:Set} s(xs:list(term label A)):=b(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K s)))xs.
Definition snoc {A:Set}(x y:term label A):=data RadixPorts.Branch[x;y].
Definition header {A:Set}(p e pad zero:term label A):=snoc p(snoc e(snoc pad zero)).
Definition walk {A:Set} xs pin pad zero cap atlas dirs(o:term label A):=equation xs(c Walk[pin;pad;zero;cap;atlas;dirs;o]).
Definition local p n:option(graph label nat):=match p,n with
 |Empty,Walk=>Some(equation(c Done[v 4;v 5;v 0;v 1;v 2;v 3])(v 6))
 |Owners,Walk=>Some(equation(v 2)(g RadixGroupCollect.Scan[b(RadixBundleHost.Groups(RadixGroupCollect.K RadixMoveTrie.Nil))[];
  g RadixGroupCollect.Stop[];g RadixGroupCollect.Output[g RadixGroupCollect.Stop[];b(RadixBundleHost.C RadixBundleHost.Start)[
  header(v 0)(v 1)(v 5)(v 6);v 4;v 7;c After[v 3;v 8;v 9;v 10]]]]))
 |Joined,PutBack=>Some(equation(c Joined[snoc(v 1)(v 0)])(v 2))
 |Joined,Resume=>Some(walk(v 1)(v 2)(v 3)(v 4)(v 5)(v 0)(v 6)(v 7))
 |_,_=>None end.
Definition acted p n:option(graph label nat):=match p,n with
 |RadixBundleHost.C RadixBundleHost.Resolved,After=>Some(equation(v 2)(c Header1[v 0;v 1;v 3;v 4;v 5;v 6;v 7;v 8]))
 |RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.Branch)),Header1=>Some(equation(v 1)(c Header2[v 0;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9]))
 |RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.Branch)),Header2=>Some(equation(v 1)(c Header3[v 2;v 0;v 3;v 4;v 5;v 6;v 7;v 8;v 9;v 10]))
 |RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.Branch)),Header3=>Some(equation(v 4)(c Append[v 9;c Resume[v 8;v 6;v 0;v 1;v 7;c Dir[v 2;v 3;v 5;v 10];v 11]]))
 |RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.Branch)),Append=>Some(equation(v 1)(c Append[v 2;c PutBack[v 0;v 3]]))
 |RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.EndKey)),Append=>Some(equation(c Joined[v 0])(v 1))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match p,n with Bundle x,Bundle y=>option_map(place Bundle)(RadixBundleHost.table x y)
 |Bundle x,C y=>acted x y|C x,C y=>local x y|_,_=>None end.
Lemma inherited p n:table(Bundle p)(Bundle n)=option_map(place Bundle)(RadixBundleHost.table p n). Proof. reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Definition valid p n h:=pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=12.
Lemma validated p n z h:checked p n z=true->z=Some h->valid p n h.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L M] V] B] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma local_ok p n:checked(C p)(C n)(local p n)=true. Proof. destruct p,n;reflexivity. Qed.
Lemma acted_ok p n:checked(Bundle p)(C n)(acted p n)=true.
Proof. destruct p as[p|[[p|p]|p]|p];try reflexivity;destruct p,n;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p][n|n]h E;try discriminate.
 - rewrite inherited in E;destruct(RadixBundleHost.table p n)as[z|]eqn:F;try discriminate;injection E as <-;
   destruct(@embedded _ _ Bundle RadixBundleHost.pos pos RadixBundleHost.aux aux RadixBundleHost.table 8 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixBundleHost.signature F)
    as[L[R[T[B[A M]]]]];repeat split;try assumption;lia.
 - exact(@validated _ _ _ _ (acted_ok p n)E).
 - exact(@validated _ _ _ _ (local_ok p n)E). Qed.
Print Assumptions signature.
