From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU Intervals ClosedTarget RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandEvents RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixArgumentMachine RadixArgumentLayout RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module A:=RadixArgumentMachine. Module L:=RadixArgumentLayout. Module W:=RadixBackendWire. Module O:=RadixOperandOwner. Module P:=RadixOperandPorts.
Inductive cmd:Set:=Forest|Visit|Resume|Next|Rest|Copy|Copied|Both(b:bool)|Attach|Inc(carry:bool)|One|Prepend(b:bool)|Advance|
 Row(k:form)|EndRows|Assoc|EndMap|Result.
Inductive symbol:Set:=Orig(k:A.symbol)|C(c:cmd).
Definition pos k:=match k with Orig s=>A.pos s|C Next|C Rest|C Copied|C One|C(Row _)|C EndRows|C Assoc|C EndMap|C Result=>true|_=>false end.
Definition aux k:=match k with Orig s=>A.aux s|C Forest|C Resume|C Advance=>4|C Visit=>5|C Attach=>6|C Next|C Copied|C(Row _)=>2|
 C Assoc|C Result=>3|C EndRows|C EndMap=>0|_=>1 end.
Definition c {U:Set} k(xs:list(term symbol U)):=node(C k)xs.
Definition raw s:=Orig(A.Orig(O.Keep s)).
Definition bit {U:Set} b(t:term symbol U):=node(raw(P.Bit b))[t].
Definition nilw {U:Set}:term symbol U:=node(raw P.End)[].
Definition v:=@var symbol nat.
Definition add k:=match k with A.Sort=>Rank|A.Global=>Global|A.Index=>Index false end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Orig(A.C A.Nil),C Forest=>Some(equation(c Result[v 1;v 2;v 0])(v 3))
 |Orig(A.C A.Cons),C Forest=>Some(equation(v 0)(c Visit[c Rest[v 1];v 2;v 3;v 4;v 5]))
 |Orig(A.C A.Owner),C Visit=>Some(equation(v 3)(c Copy[c Attach[v 0;v 1;v 2;v 4;v 5;v 6]]))
 |Orig(A.C(A.Op op)),C Visit=>Some(equation(v 3)(c(Inc true)[c Advance[c Next[v 0;c Next[v 1;v 2]];
  c(Row(Operator op))[nilw;v 4];v 5;v 6]]))
 |Orig(A.C(A.Lit k)),C Visit=>Some(equation(v 2)(c(Inc true)[c Advance[v 1;c(Row(add k))[v 0;v 3];v 4;v 5]]))
 |C Next,C Resume=>Some(equation(v 0)(c Visit[v 1;v 2;v 3;v 4;v 5]))
 |C Rest,C Resume=>Some(equation(v 0)(c Forest[v 1;v 2;v 3;v 4]))
 |Orig(A.Orig(O.Keep P.End)),C Copy=>Some(equation(c Copied[nilw;nilw])(v 0))
 |Orig(A.Orig(O.Keep(P.Bit b))),C Copy=>Some(equation(v 0)(c Copy[c(Both b)[v 1]]))
 |C Copied,C(Both b)=>Some(equation(c Copied[bit b(v 0);bit b(v 1)])(v 2))
 |C Copied,C Attach=>Some(equation(v 3)(c Visit[v 4;v 0;v 5;c Assoc[v 2;v 1;v 6];v 7]))
 |Orig(A.Orig(O.Keep P.End)),C(Inc _)=>Some(equation(c One[nilw])(v 0))
 |Orig(A.Orig(O.Keep(P.Bit b))),C(Inc carry)=>Some(equation(v 0)(c(Inc(carry&&b))[c(Prepend(xorb b carry))[v 1]]))
 |C One,C(Prepend b)=>Some(equation(c One[bit b(v 0)])(v 1))
 |C One,C Advance=>Some(equation(v 1)(c Resume[v 0;v 2;v 3;v 4]))|_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?7)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];try(destruct p,n;reflexivity);destruct p,n;try destruct k;try destruct c0;try reflexivity;
 repeat match goal with d:RadixOperandForest.T.degree|-_=>destruct d|k:O.cmd|-_=>destruct k|p:P.symbol|-_=>destruct p|q:A.cmd|-_=>destruct q|s:O.symbol|-_=>destruct s end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 7.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] G] Bnd];repeat split;auto using conservation,internal_ok. Qed.
Definition bytes {U:Set} k:term symbol U:=rename Orig(A.bytes k).
Definition source {U:Set} w src e:term symbol U:=rename Orig(A.drawing w src e).
Definition pile {U:Set} w src es:term symbol U:=rename Orig(A.pile w src es(A.c A.Nil[])).
Fixpoint rows {U:Set} es:term symbol U:=match es with []=>c EndRows[]|Atom k p::xs=>c(Row k)[bytes p;rows xs]|Move _::xs=>rows xs end.
Fixpoint assoc {U:Set} w ds:term symbol U:=match ds with []=>c EndMap[]|(src,pos)::xs=>c Assoc[bytes(digits w src);bytes(digits w pos);assoc w xs]end.
Definition taking {U:Set} w src i e jobs es ds(o:term symbol U):=equation(source w src e)(c Visit[jobs;bytes(digits w i);rows es;assoc w ds;o]).
Definition returned {U:Set} w i jobs es ds(o:term symbol U):=equation jobs(c Resume[bytes(digits w i);rows es;assoc w ds;o]).
Definition forest {U:Set} w src i exprs es ds(o:term symbol U):=equation(pile w src exprs)(c Forest[bytes(digits w i);rows es;assoc w ds;o]).
Lemma copy {U:Set} bs:forall(o:term symbol U),W.path pos table(equation(bytes bs)(c Copy[o]))(O.timing bs)(O.timing bs)
 (equation(c Copied[bytes bs;bytes bs])o).
Proof. induction bs;intros;[apply W.one,W.firing;reflexivity|];replace(O.timing(a::bs))with(1+(O.timing bs+1))by(unfold O.timing;cbn [length];lia).
 eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply IHbs|apply W.one,W.firing;reflexivity]. Qed.
Lemma inc {U:Set} bs:forall carry(o:term symbol U),W.path pos table(equation(bytes bs)(c(Inc carry)[o]))(O.timing bs)(O.timing bs)
 (equation(c One[bytes(digits(length bs)(number bs+Nat.b2n carry))])o).
Proof. induction bs as [|x bs IH];intros;[apply W.one,W.firing;reflexivity|];replace(O.timing(x::bs))with(1+(O.timing bs+1))by(unfold O.timing;cbn [length];lia).
 change(number(x::bs))with(bitnum x(number bs));replace(bitnum x(number bs)+Nat.b2n carry)
 with(bitnum(xorb x carry)(number bs+Nat.b2n(carry&&x)))by(destruct x,carry;unfold bitnum;cbn;lia).
 cbn [length];rewrite digits_bit;eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply IH|apply W.one,W.firing;reflexivity]. Qed.
Lemma inc_id {U:Set} w i(o:term symbol U):i<2^w->W.path pos table(equation(bytes(digits w i))(c(Inc true)[o]))(2*w+1)(2*w+1)
 (equation(c One[bytes(digits w(S i))])o).
Proof. intro Fit;pose proof(@inc U(digits w i)true o)as R;unfold O.timing in R;rewrite digits_length,digits_number in R by assumption;
 change(Nat.b2n true)with 1 in R;replace(i+1)with(S i)in R by lia;exact R. Qed.
Lemma copy_id {U:Set} w i(o:term symbol U):W.path pos table(equation(bytes(digits w i))(c Copy[o]))(2*w+1)(2*w+1)
 (equation(c Copied[bytes(digits w i);bytes(digits w i)])o).
Proof. pose proof(@copy U(digits w i)o)as R;unfold O.timing in R;now rewrite digits_length in R. Qed.
Definition atomic src a:=match a with L.Sort n=>Atom Rank(digits src n)|L.Global n=>Atom Global(digits src n)|L.Index n=>Atom(Index false)(digits src n)end.
Fixpoint emit src e es:=match e with L.Leaf a=>atomic src a::es|L.Owner _ x=>emit src x es
 |L.Fork op l r=>emit src r(emit src l(Atom(Operator op)[]::es))end.
Fixpoint index e i ds:=match e with L.Leaf _=>ds|L.Owner j x=>index x i((j,i)::ds)|L.Fork _ l r=>index r(S i+L.tokens l)(index l(S i)ds)end.
Definition amt w:=1+((2*w+1)+1).
Fixpoint fee w e:=match e with L.Leaf _=>amt w|L.Owner _ x=>amt w+fee w x|L.Fork _ l r=>amt w+(1+(fee w l+(1+fee w r)))end.
Theorem walk {U:Set} w src e:forall i jobs es ds(o:term symbol U),i+L.tokens e<=2^w->
 W.path pos table(taking w src i e jobs es ds o)(fee w e)(fee w e)(returned w(i+L.tokens e)jobs(emit src e es)(index e i ds)o).
Proof. induction e as [a|op l IHl r IHr|p e IH];intros i jobs es ds o Capacity.
 - destruct a;cbn [fee amt]. all:eapply W.step;[apply W.firing;reflexivity|].
   all:eapply W.link;[apply inc_id;unfold L.tokens in Capacity;cbn [L.term L.atom_tree ClosedTarget.size]in Capacity;lia|];
   replace(i+L.tokens(L.Leaf _))with(S i)by(unfold L.tokens;cbn;lia);apply W.one,W.firing;reflexivity.
 - cbn [fee];eapply W.link;[unfold amt;eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply inc_id;unfold L.tokens in Capacity;cbn [L.term ClosedTarget.size]in Capacity;lia|apply W.one,W.firing;reflexivity]|].
   eapply W.step;[apply W.firing;reflexivity|]. eapply W.link;[apply (IHl (S i) _ (Atom(Operator op)[]::es) ds o);unfold L.tokens in *;cbn [L.term ClosedTarget.size]in Capacity;lia|].
   eapply W.step;[apply W.firing;reflexivity|].
   replace(i+L.tokens(L.Fork op l r))with(S i+L.tokens l+L.tokens r)by(unfold L.tokens;cbn;lia).
   apply (IHr (S i+L.tokens l) jobs (emit src l(Atom(Operator op)[]::es))(index l(S i)ds)o);unfold L.tokens in *;cbn [L.term ClosedTarget.size]in Capacity;lia.
 - cbn [fee];eapply W.link;[unfold amt;eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply copy_id|apply W.one,W.firing;reflexivity]|].
   apply (IH i jobs es ((p,i)::ds)o);exact Capacity.
Qed.
Fixpoint all_events src rs es:=match rs with []=>es|e::rs'=>all_events src rs'(emit src e es)end.
Fixpoint all_index rs i ds:=match rs with []=>ds|e::rs'=>all_index rs'(i+L.tokens e)(index e i ds)end.
Fixpoint total_cost w rs:=match rs with []=>1|e::rs'=>1+(fee w e+(1+total_cost w rs'))end.
Definition result {U:Set} w i es ds(o:term symbol U):=equation(c Result[rows es;assoc w ds;bytes(digits w i)])o.
Theorem sweep {U:Set} w src rs:forall i es ds(o:term symbol U),i+L.total rs<=2^w->
 W.path pos table(forest w src i rs es ds o)(total_cost w rs)(total_cost w rs)
 (result w(i+L.total rs)(all_events src rs es)(all_index rs i ds)o).
Proof. induction rs as [|e rs IH];intros.
 - replace(i+L.total [])with i by(unfold L.total;cbn;lia);apply W.one,W.firing;reflexivity.
 - cbn [total_cost];change(L.total(e::rs))with(L.tokens e+L.total rs)in *;eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply (@walk U w src e i _ es ds o);lia|]. eapply W.step;[apply W.firing;reflexivity|].
   rewrite Nat.add_assoc;apply(IH(i+L.tokens e)(emit src e es)(index e i ds)o);lia.
Qed.
Lemma positioned e:forall i ds,index e i ds=rev(L.locate e i)++ds.
Proof. induction e;intros i ds;cbn [index L.locate rev List.app];try reflexivity;
 rewrite ?IHe,?IHe1,?IHe2,?rev_app_distr;repeat rewrite <-app_assoc;reflexivity. Qed.
Lemma directory rs:forall i ds,all_index rs i ds=rev(L.directory rs i)++ds.
Proof. induction rs;intros;cbn [all_index L.directory rev List.app];[reflexivity|rewrite IHrs,positioned,rev_app_distr,app_assoc;reflexivity]. Qed.
Fixpoint mass e:=match e with L.Leaf _=>1|L.Fork _ l r=>S(mass l+mass r)|L.Owner _ x=>S(mass x)end.
Definition volume rs:=fold_right(fun e n=>mass e+n)0 rs.
Lemma mass_pos e:0<mass e. Proof. destruct e;cbn [mass];lia. Qed.
Lemma per_cost w e:fee w e<=(2*w+5)*mass e.
Proof. induction e;cbn [fee mass];unfold amt;rewrite ?Nat.mul_succ_r,?Nat.mul_add_distr_l,?Nat.mul_1_r;lia. Qed.
Lemma cost w rs:total_cost w rs<=1+(2*w+7)*volume rs.
Proof. induction rs as [|e rs IH];[unfold volume;cbn;lia|];cbn [total_cost];change(volume(e::rs))with(mass e+volume rs);
 rewrite Nat.mul_add_distr_l;pose proof(per_cost w e);pose proof(mass_pos e).
 replace((2*w+7)*mass e)with((2*w+5)*mass e+2*mass e)by nia;lia. Qed.
Lemma event_count src e:forall es,length(emit src e es)=L.tokens e+length es.
Proof. induction e;intro;cbn [emit L.tokens L.term];[destruct a;reflexivity|rewrite IHe2,IHe1;unfold L.tokens;cbn [L.term ClosedTarget.size length];lia|apply IHe]. Qed.
Lemma text_count src rs:forall es,length(all_events src rs es)=L.total rs+length es.
Proof. induction rs;intros;[reflexivity|cbn [all_events];change(L.total(a::rs))with(L.tokens a+L.total rs);rewrite IHrs,event_count;lia]. Qed.
Print Assumptions sweep.
