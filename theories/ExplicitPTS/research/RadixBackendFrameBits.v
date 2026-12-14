From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendRows RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Rows:=RadixBackendRows.
Module W:=RadixBackendWire.
Inductive op :Set:=Inc|EQ(b:bool)|Right(s bit:bool)|High(s:bool)|Return(s:bool)|Prepend(b:bool)|Dec|GT(b:bool)|ReadGT(c b:bool)|MoreGT(c:bool).
Inductive label:Set:=Old(s:Rows.label)|New(k:op).
Definition pos k:=match k with Old s=>Rows.positive s|New(Return _)=>true|_=>false end.
Definition aux k:=match k with Old s=>Rows.arity s|New(EQ _)|New(Right _ _)|New(GT _)|New(ReadGT _ _)=>2|_=>1 end.
Definition hd h:=Old(Rows.hd h).
Definition digits {A:Set} bs:=@PRAMPortData.datum label hd A (fun _=>node(hd E)[]) (stream bs).
Definition ret {A:Set} s (p o:term label A):=equation(node(New(Return s))[p])o.
Definition table p n:option(graph label nat):=let v:=@var label nat in match p,n with
 | Old x,Old y=>option_map(place Old)(Rows.table x y)
 | Old(Rows.Old(RadixBackendRecord.Data E)),New Inc=>Some(ret true (node(hd(Digit true))[node(hd E)[]])(v 0))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit b))),New Inc=>if b then Some(equation(v 0)(node(New Inc)[node(New(Prepend false))[v 1]]))
     else Some(ret true (node(hd(Digit true))[v 0])(v 1))
 | New(Return s),New(Prepend b)=>Some(ret s (node(hd(Digit b))[v 0])(v 1))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New(EQ s)=>Some(equation(v 0)(node(New(High s))[v 1]))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit b))),New(EQ s)=>Some(equation(v 1)(node(New(Right s b))[v 0;v 2]))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New(Right s b)=>Some(equation(v 0)
     (node(New(EQ(s && negb b)))[node(hd E)[];node(New(Prepend b))[v 1]]))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit x))),New(Right s b)=>Some(equation(v 1)
     (node(New(EQ(s && Bool.eqb b x)))[v 0;node(New(Prepend b))[v 2]]))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New(High s)=>Some(ret s (node(hd E)[])(v 0))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit x))),New(High s)=>Some(equation(v 0)(node(New(High(s && negb x)))[v 1]))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New Dec=>Some(ret true (node(hd E)[])(v 0))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit b))),New Dec=>if b then Some(ret true (node(hd(Digit false))[v 0])(v 1))
     else Some(equation(v 0)(node(New Dec)[node(New(Prepend true))[v 1]]))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New(GT s)=>Some(equation(v 0)(node(New(MoreGT s))[v 1]))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit b))),New(GT s)=>Some(equation(v 1)(node(New(ReadGT s b))[v 0;v 2]))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New(ReadGT s b)=>Some(equation(v 0)
     (node(New(GT(b || s)))[node(hd E)[];node(New(Prepend b))[v 1]]))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit x))),New(ReadGT s b)=>Some(equation(v 1)
     (node(New(GT(if Bool.eqb b x then s else b)))[v 0;node(New(Prepend b))[v 2]]))
 | Old(Rows.Old(RadixBackendRecord.Data E)),New(MoreGT s)=>Some(ret s (node(hd E)[])(v 0))
 | Old(Rows.Old(RadixBackendRecord.Data(Digit x))),New(MoreGT s)=>Some(equation(v 0)(node(New(MoreGT(s && negb x)))[v 1]))
 | _,_=>None end.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?5) end end.
Lemma local_rows p n : tested p n=true.
Proof.
 destruct p as [p|p],n as [n|n];try reflexivity;destruct p,n;try destruct s;try destruct h;repeat match goal with b:bool |- _=>destruct b end;reflexivity.
Qed.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(Rows.table x y).
Proof. destruct x as [x|k],y;try destruct x;try destruct h;repeat match goal with b:bool |- _=>destruct b end;reflexivity. Qed.
Theorem signature : rules_well_formed pos aux table 5.
Proof.
 intros p n g T;pose proof(local_rows p n)as H;destruct p as [p|p],n as [n|n].
 { rewrite inherited in T;destruct(Rows.table p n)as [z|]eqn:R0;try discriminate;inversion T;subst.
   now apply (embedded Old Rows.positive pos Rows.arity aux Rows.table 5 p n z (fun _=>eq_refl)(fun _=>eq_refl)Rows.signature R0). }
 all:cbn [tested] in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
  destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.
Lemma carry {A:Set} bs (o:term label A) : exists d,W.path pos table (equation(digits bs)(node(New Inc)[o])) d d
 (ret true (digits(increment bs))o) /\ d<=2*length bs+1.
Proof.
 revert o;induction bs as [|[|] tl IH];intro o.
 - exists 1;split;[apply W.one,W.firing;reflexivity|lia].
 - destruct(IH (node(New(Prepend false))[o]))as [d [Run Cost]].
   exists (1+(d+1));split;[|cbn [length];lia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
 - exists 1;split;[apply W.one,W.firing;reflexivity|lia].
Qed.
Definition eq_state s p q:=s && (number p=?number q).
Lemma bits_eq s b x p q: eq_state s (b::p)(x::q)=eq_state (s && Bool.eqb b x)p q.
Proof.
 unfold eq_state;destruct s,b,x;cbn [number Nat.b2n andb Bool.eqb];try reflexivity;
 apply Bool.eq_true_iff_eq;rewrite ?Nat.eqb_eq;lia.
Qed.
Lemma high {A:Set} bs s (o:term label A):W.path pos table (equation(digits bs)(node(New(High s))[o]))
 (S(length bs)) (S(length bs)) (ret (eq_state s [] bs) (digits[]) o).
Proof.
 revert s;induction bs as [|b tl IH];intros s.
 - unfold eq_state;rewrite Nat.eqb_refl,andb_true_r;apply W.one,W.firing;reflexivity.
 - cbn [length].
   replace(eq_state s [] (b::tl)) with (eq_state(s && negb b)[] tl).
   + eapply W.step with(v:=1);[apply W.firing;reflexivity|apply IH].
   + unfold eq_state;destruct s,b;cbn [number Nat.b2n andb negb];apply Bool.eq_true_iff_eq;rewrite ?Nat.eqb_eq;lia.
Qed.
Lemma compare {A:Set} p : forall q s(o:term label A),exists d,
 W.path pos table (equation(digits p)(node(New(EQ s))[digits q;o])) d d (ret(eq_state s p q)(digits p)o) /\
 d<=3*length p+length q+2.
Proof.
 induction p as [|b tl IH];intros q s o.
 - exists(1+S(length q));split;[eapply W.link;[apply W.one,W.firing;reflexivity|apply high]|cbn;lia].
 - destruct q as [|x tail].
   + destruct(IH [] (s && negb b)(node(New(Prepend b))[o]))as [d [Run Cost]].
     exists(1+(1+(d+1)));split;[|cbn [length] in *;lia].
     replace(eq_state s(b::tl)[]) with (eq_state(s && negb b)tl []).
     * eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|].
       eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
     * unfold eq_state;destruct s,b;cbn [number Nat.b2n andb negb];apply Bool.eq_true_iff_eq;rewrite ?Nat.eqb_eq;lia.
   + destruct(IH tail(s && Bool.eqb b x)(node(New(Prepend b))[o]))as [d [Run Cost]].
     exists(1+(1+(d+1)));split;[|cbn [length] in *;lia]. rewrite bits_eq.
     eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|].
     eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
Qed.
Print Assumptions compare.

Fixpoint decrement p:=match p with []=>[]|true::tl=>false::tl|false::tl=>true::decrement tl end.
Lemma dec_length p:length(decrement p)=length p.
Proof. induction p as[|[|] tl H];cbn;congruence. Qed.
Lemma dec_value p:0<number p->number(decrement p)=pred(number p).
Proof.
 induction p as[|[|] tl IH];cbn [number decrement Nat.b2n];intros P;try lia.
Qed.
Lemma borrow {A:Set} bs (o:term label A) : exists d,W.path pos table (equation(digits bs)(node(New Dec)[o])) d d
 (ret true (digits(decrement bs))o) /\ d<=2*length bs+1.
Proof.
 revert o;induction bs as [|[|] tl IH];intro o.
 - exists 1;split;[apply W.one,W.firing;reflexivity|lia].
 - exists 1;split;[apply W.one,W.firing;reflexivity|lia].
 - destruct(IH (node(New(Prepend true))[o]))as [d [Run Cost]].
   exists (1+(d+1));split;[|cbn [length];lia].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
Qed.
Definition gt_state s p q:=if number p=?number q then s else number q <? number p.
Lemma gt_digits s p q b x:gt_state s(b::p)(x::q)=gt_state(if Bool.eqb b x then s else b)p q.
Proof.
 unfold gt_state;destruct b,x;cbn [number Nat.b2n Bool.eqb];
 repeat match goal with |- context[?a=? ?b]=>destruct (Nat.eqb_spec a b) end;
 repeat match goal with |- context[?a<? ?b]=>destruct (Nat.ltb_spec0 a b) end;try reflexivity;lia.
Qed.
Lemma gt_zero s q:gt_state s [] q=eq_state s [] q.
Proof. unfold gt_state,eq_state;destruct(0=?number q)eqn:E;cbn [number];rewrite E;
 [now rewrite andb_true_r|rewrite andb_false_r;apply Nat.ltb_ge;lia]. Qed.
Lemma more_gt {A:Set} bs s (o:term label A):W.path pos table (equation(digits bs)(node(New(MoreGT s))[o]))
 (S(length bs))(S(length bs))(ret(gt_state s [] bs)(digits[])o).
Proof.
 rewrite gt_zero;revert s;induction bs as[|b tl IH];intro s.
 - unfold eq_state;rewrite Nat.eqb_refl,andb_true_r;apply W.one,W.firing;reflexivity.
 - replace(eq_state s [] (b::tl)) with(eq_state(s && negb b)[] tl).
   + eapply W.step with(v:=1);[apply W.firing;reflexivity|apply IH].
   + unfold eq_state;destruct s,b;cbn [number Nat.b2n andb negb];apply Bool.eq_true_iff_eq;rewrite ?Nat.eqb_eq;lia.
Qed.
Theorem greater {A:Set} p : forall q s(o:term label A),exists d,
 W.path pos table (equation(digits p)(node(New(GT s))[digits q;o])) d d (ret(gt_state s p q)(digits p)o) /\
 d<=3*length p+length q+2.
Proof.
 induction p as [|b tl IH];intros q s o.
 - exists(1+S(length q));split;[eapply W.link;[apply W.one,W.firing;reflexivity|apply more_gt]|cbn;lia].
 - destruct q as [|x tail].
   + destruct(IH [] (b || s)(node(New(Prepend b))[o]))as [d [Run Cost]].
     exists(1+(1+(d+1)));split;[|cbn [length] in *;lia].
     replace(gt_state s(b::tl)[]) with(gt_state(b || s)tl []).
     * eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|].
       eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
     * change (gt_state (b || s) tl []=gt_state s (b::tl)(false::[]));rewrite gt_digits;now destruct b.
   + destruct(IH tail(if Bool.eqb b x then s else b)(node(New(Prepend b))[o]))as [d [Run Cost]].
     exists(1+(1+(d+1)));split;[|cbn [length] in *;lia]. rewrite gt_digits.
     eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|].
     eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
Qed.
Lemma test_gt p q:gt_state false p q=(number q<?number p).
Proof. unfold gt_state;destruct(Nat.eqb_spec(number p)(number q));[now rewrite e,Nat.ltb_irrefl|reflexivity]. Qed.
Print Assumptions greater.
