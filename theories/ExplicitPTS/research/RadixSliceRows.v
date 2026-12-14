From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixSliceMath RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module M:=RadixSliceMath.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Nil|IDs|Ranges|TokenEnd|TokenBit(b:bool)|TokenNil|Tokens|Empty|Open|Owners|Row|Bounds|EndRows
 |Walk|SeenRange|SeenToken|Receive|Drop|Trim|Done|DiscardToken|Discarded|Translate|Back(b:bool)|ID|Add|OpenNew|Insert|Switch
 |NoRanges|NoWords|Unreverse|List_|Emit|Finished.
Inductive label:Set:=K(s:M.label)|C(s:cmd).
Definition pos k:=match k with K s=>M.pos s|C Nil|C IDs|C Ranges|C TokenEnd|C(TokenBit _)|C TokenNil|C Tokens|C Empty|C Open|C Owners|C Row|C Bounds|C EndRows|C Done|C ID|C List_|C Finished=>true|_=>false end.
Definition aux k:=match k with K s=>M.aux s|C Nil|C TokenEnd|C TokenNil|C Empty|C EndRows|C Done=>0|C IDs|C Tokens|C Bounds|C Unreverse=>2
 |C Ranges|C Open|C Row=>3|C Owners=>4|C Walk=>8|C SeenRange|C Receive|C Discarded=>9|C SeenToken=>11|C DiscardToken|C Switch=>10
 |C Add|C Insert=>12|C OpenNew=>14|C NoRanges=>7|C NoWords=>6|C Emit|C Finished=>5|_=>1 end.
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition k {U:Set} s(xs:list(term label U)):=node(K s)xs.
Definition v:=@var label nat.
Definition walk {U:Set} ids s ts a bound cur owners acc(o:term label U):=equation ids(c Walk[s;ts;a;bound;cur;owners;acc;o]).
Definition row {U:Set} id p e tail:=@c U Row[id;c Bounds[p;e];tail].
Definition table(p n:label):option(graph label nat):=match n,p with
 |K n,K p=>option_map(place K)(M.table p n)
 |C Walk,C IDs=>Some(equation(v 2)(c SeenRange[v 0;v 1;v 3;v 4;v 5;v 6;v 7;v 8;v 9]))
 |C SeenRange,C Ranges=>Some(equation(v 5)(c SeenToken[v 3;v 4;v 0;v 1;v 2;v 6;v 7;v 8;v 9;v 10;v 11]))
 |C SeenToken,C Tokens=>Some(equation(v 4)(k(M.C(M.Read false false true))[v 5;v 7;v 8;c Receive[v 2;v 3;v 6;v 0;v 1;v 9;v 10;v 11;v 12]]))
 |C Receive,K(M.C(M.Result M.Prefix))=>Some(equation(v 2)(c Drop[c DiscardToken[v 0;v 1;v 3;v 4;v 5;v 6;v 7;v 8;v 9;v 10]]))
 |C Drop,K M.End=>Some(equation(c Done[])(v 0))
 |C Drop,K(M.Bit _)=>Some(equation(v 0)(c Drop[v 1]))
 |C DiscardToken,C Done=>Some(equation(v 4)(c Trim[c Discarded[v 0;v 1;v 2;v 3;v 5;v 6;v 7;v 8;v 9]]))
 |C Trim,C TokenEnd=>Some(equation(c Done[])(v 0))
 |C Trim,C(TokenBit _)=>Some(equation(v 0)(c Trim[v 1]))
 |C Discarded,C Done=>Some(walk(v 2)(v 3)(v 4)(v 0)(v 1)(v 5)(v 6)(v 7)(v 8))
 |C Receive,K(M.C(M.Result M.Inside))=>Some(equation(v 4)(c Translate[c Add[v 0;v 1;v 2;v 3;v 5;v 6;v 7;v 8;v 9;v 10;v 11;v 12]]))
 |C Receive,K(M.C(M.Result M.Owner))=>Some(equation(v 6)(c Translate[c OpenNew[v 0;v 1;v 2;v 3;v 4;v 5;v 7;v 8;v 9;v 10;v 11;v 12;v 13;v 14]]))
 |C Translate,K M.End=>Some(equation(c ID[k M.LocalEnd[]])(v 0))
 |C Translate,K(M.Bit b)=>Some(equation(v 0)(c Translate[c(Back b)[v 1]]))
 |C(Back b),C ID=>Some(equation(c ID[k(M.LocalBit b)[v 0]])(v 1))
 |C Add,C ID=>Some(equation(v 9)(c Insert[v 0;v 3;v 4;v 1;v 2;v 5;v 6;v 7;v 8;v 10;v 11;v 12]))
 |C Insert,C Open=>Some(walk(v 8)(v 9)(v 11)(v 6)(v 7)(c Open[v 0;v 1;row(v 3)(v 4)(v 5)(v 2)])(v 12)(c Tokens[v 10;v 13])(v 14))
 |C OpenNew,C ID=>Some(equation(v 11)(c Switch[c Open[v 5;v 6;row(v 0)(v 3)(v 4)(c EndRows[])];v 7;v 8;v 9;v 10;v 1;v 2;v 12;v 13;v 14]))
 |C Switch,C Empty=>Some(walk(v 1)(v 2)(v 4)(v 5)(v 6)(v 0)(v 7)(c Tokens[v 3;v 8])(v 9))
 |C Switch,C Open=>Some(walk(v 4)(v 5)(v 7)(v 8)(v 9)(v 3)(c Owners[v 0;v 1;v 2;v 10])(c Tokens[v 6;v 11])(v 12))
 |C Walk,C Nil=>Some(equation(v 0)(c NoRanges[v 1;v 2;v 3;v 4;v 5;v 6;v 7]))
 |C NoRanges,C Nil=>Some(equation(v 0)(c NoWords[v 1;v 2;v 3;v 4;v 5;v 6]))
 |C NoWords,C TokenNil=>Some(equation(v 4)(c Unreverse[c TokenNil[];c Emit[v 0;v 1;v 2;v 3;v 5]]))
 |C Unreverse,C Tokens=>Some(equation(v 1)(c Unreverse[c Tokens[v 0;v 2];v 3]))
 |C Unreverse,C TokenNil=>Some(equation(c List_[v 0])(v 1))
 |C Emit,C List_=>Some(equation(c Finished[v 0;v 3;v 4;v 1;v 2])(v 5))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(M.table p n). Proof. reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;
 repeat match goal with s:M.cmd|-_=>destruct s|m:M.kind|-_=>destruct m end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(M.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   eapply embedded;[exact(fun _=>eq_refl)|exact(fun _=>eq_refl)|apply M.signature|exact R].
 - pose proof(local(K p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
 - discriminate.
 - pose proof(local(C p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Print Assumptions signature.
