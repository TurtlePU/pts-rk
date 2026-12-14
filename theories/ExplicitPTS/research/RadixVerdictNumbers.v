From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixVerdictWire.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace RadixScatterNextFlatten RadixSeedFeed RadixScatterNextGeometry.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module U:=RadixScatterNextLinearTrace.
Local Abbreviation run:=(U.line pos table).
Local Abbreviation h:=RadixScatterNextFlatten.home_width.
Inductive canonical:list bool->Prop:=empty:canonical []|unit_:canonical [true]|cons_ b tl:tl<>[]->canonical tl->canonical(b::tl).
Lemma strictly bs:canonical bs->bs<>[]->0<number bs.
Proof. induction 1;intro N;[contradiction|cbn;lia|cbn[number];specialize(IHcanonical H);lia]. Qed.
Lemma size bs:canonical bs->length bs=h(number bs).
Proof. induction 1;try reflexivity;cbn [length number];rewrite(@RadixScatterNextFlatten.width_bit b _ (strictly H0 H));congruence. Qed.
Lemma incr_live bs:increment bs<>[]. Proof. destruct bs as[|[|] tl];discriminate. Qed.
Lemma normal_inc bs:canonical bs->canonical(increment bs).
Proof. induction 1.
 - constructor.
 - cbn;apply cons_;[discriminate|constructor].
 - destruct b;cbn[increment];apply cons_;auto using incr_live. Qed.
Lemma increment_wire {A:Set}bs:forall(o:term symbol A),exists d0,run(equation(word bs)(c Inc[o]))d0
 (equation(r Word[word(increment bs)])o) /\ d0<=2*length bs+1.
Proof. induction bs as[|[|] bs IH];intro o.
 - exists 1;split;[apply U.once;reflexivity|lia].
 - destruct(IH(c Carry[o]))as[t[R T]];exists(S(t+1));split;[eapply U.fire;[reflexivity|];eapply U.join;[exact R|apply U.once;reflexivity]|cbn[length];lia].
 - exists 1;split;[apply U.once;reflexivity|lia]. Qed.
Theorem count {A:Set}w xs:forall(o:term symbol A),exists bs d0,run(equation(roots w xs)(c Count[o]))d0
 (equation(r Counted[word bs;roots w xs])o) /\ canonical bs /\ number bs=length xs /\ d0<=(length xs+1)*(2*h(length xs)+5).
Proof. induction xs as[|[l r0] xs IH];intro o.
 - exists [],1;split;[apply U.once;reflexivity|split;[constructor|split;[reflexivity|cbn;lia]]].
 - destruct(IH(c Restore[root w l;root w r0;o]))as[bs[d0[Run[Ok[V Bound]]]]].
   destruct(@increment_wire A bs(c Push[root w l;root w r0;roots w xs;o]))as[k[Inc Limit]].
   exists(increment bs), (S(d0+S(k+1)));split.
   + eapply U.fire;[reflexivity|];eapply U.join;[exact Run|];eapply U.fire;[reflexivity|];eapply U.join;[exact Inc|apply U.once;reflexivity].
   + split;[apply normal_inc,Ok|];split;[rewrite increment_value,V;reflexivity|].
     rewrite(size Ok),V in Limit;cbn [length];assert(h(length xs)<=h(S(length xs)))by(apply Nat.log2_up_le_mono;lia);nia. Qed.
Lemma measure {A:Set} bs:forall(o:term symbol A),let n:=length bs in run(equation(word bs)(c Measure[o]))(2*n+1)
 (equation(r Measured[word(repeat false n);word(repeat true n)])o).
Proof. induction bs;intro o;cbn [length];[apply U.once;reflexivity|];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia;destruct a;(eapply U.fire;[reflexivity|];eapply U.join;[apply IHbs|apply U.once;reflexivity]). Qed.
Lemma blank {A:Set} n:forall(o:term symbol A),run(equation(field n)(c Blank[o]))(2*n+1)(equation(r Blanked[field n;word(repeat false n)])o).
Proof. induction n;intro o;[apply U.once;reflexivity|];replace(2*S n+1)with(S((2*n+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHn|apply U.once;reflexivity]. Qed.
Lemma trim {A:Set}bs(g u o:term symbol A):run(equation(raw bs)(c Trim[g;u;o]))(S(length bs))(equation(r Sized[g;u])o).
Proof. induction bs;[apply U.once;reflexivity|destruct a;(eapply U.fire;[reflexivity|apply IHbs])]. Qed.
Fixpoint prefix {A:Set}bs(t:term symbol A):term symbol A:=match bs with []=>t|b::tl=>bit b(prefix tl t)end.
Lemma prefix_word {A:Set} bs xs:prefix bs(@word A xs)=word(bs++xs).
Proof. induction bs;[reflexivity|cbn [prefix app word];congruence]. Qed.
Lemma padding {A:Set}n:forall(u o:term symbol A),run(equation(field n)(c Pad[u;o]))(2*n+1)(equation(r Sized[field n;prefix(repeat false n)u])o).
Proof. induction n;intros;[apply U.once;reflexivity|];replace(2*S n+1)with(S((2*n+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHn|apply U.once;reflexivity]. Qed.
Lemma resize {A:Set}n:forall bs(u o:term symbol A),exists d0,run(equation(raw bs)(c Resize[field n;u;o]))d0
 (equation(r Sized[field n;prefix(RadixSeedFeed.resized n bs)u])o) /\d0<=3*n+length bs+3.
Proof. induction n;intros[|b bs]u o.
 - exists 2;split;[do 2(eapply U.fire;[reflexivity|]);constructor|lia].
 - exists(S(S(S(length bs))));split;[do 2(eapply U.fire;[reflexivity|]);apply trim|cbn [length];lia].
 - exists(S(2*S n+1));split;[rewrite RadixSeedFeed.resized_empty;eapply U.fire;[reflexivity|apply padding]|lia].
 - destruct(IHn bs u (c(Back b)[o]))as[d0[R E]];exists(S(S(d0+1)));split;[do 2(eapply U.fire;[reflexivity|]);eapply U.join;[exact R|apply U.once;reflexivity]|cbn[length];lia]. Qed.
Corollary bounded {A:Set}n w x suffix(o:term symbol A):x<2^w->exists d0,run(equation(raw(digits w x))(c Resize[field n;word suffix;o]))d0
 (equation(r Sized[field n;word(digits n x++suffix)])o) /\d0<=3*n+w+3.
Proof. intro Fit;destruct(@resize A n(digits w x)(word suffix)o)as[d0[R T]];rewrite RadixSeedFeed.resized_digits,digits_number,prefix_word in R by exact Fit;rewrite digits_length in T;eauto. Qed.
Lemma drop {A:Set}bs(o:term symbol A):run(equation(word bs)(c DropIndex[o]))(S(length bs))(equation(r Word[e])o).
Proof. induction bs;[apply U.once;reflexivity|destruct a;(eapply U.fire;[reflexivity|apply IHbs])]. Qed.
Lemma next_index {A:Set} n i carry(o:term symbol A):run(equation(word(digits n i))(c(CopyInc carry)[o]))(2*n+1)
 (equation(r Index[word(digits n i);word(digits n i);word(digits n(i+Nat.b2n carry))])o).
Proof. revert i carry o;induction n;intros i carry o;[apply U.once;reflexivity|];replace(2*S n+1)with(S((2*n+1)+1))by lia.
 set(b:=Nat.odd i);set(hi:=Nat.div2 i).
 assert(E:i=Nat.b2n b+2*hi)by(unfold b,hi;pose proof(Nat.div2_odd i);lia).
 assert(Q:digits(S n)(i+Nat.b2n carry)=xorb b carry::digits n(hi+Nat.b2n(b&&carry)))by(rewrite E at 1;apply RadixScatterNextGeometry.inc_word).
 rewrite Q;change(digits(S n)i)with(b::digits n hi);destruct b;(eapply U.fire;[reflexivity|];eapply U.join;[apply IHn|apply U.once;reflexivity]). Qed.
Print Assumptions count.
Print Assumptions bounded.
