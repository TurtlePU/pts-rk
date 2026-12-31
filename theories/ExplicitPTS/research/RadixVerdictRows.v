From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixVerdictWire RadixVerdictNumbers.
From PTSrk.ExplicitPTS.research Require RadixGatherSeed RadixSeedFeed RadixLevelGather SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation run:=(U.line pos table).
Definition place_of x:=match x with guard _=>SparseViewNames.Original 0|window i _=>SparseViewNames.Window i 0 end.
Definition extent x:=match x with guard l|window _ l=>l end.
Definition facts w x:=extent x<2^w /\ match x with guard _=>True|window i _=>i<2^w end.
Definition ok w (lr:pairing):=facts w(fst lr) /\ facts w(snd lr).
Definition address coord x:=RadixLevelGather.bits coord(place_of x).
Theorem convert {A:Set} w coord rw x(o:term symbol A):facts w x->exists n,run(equation(root w x)(c Root[field coord;field rw;o]))n
 (equation(r Converted[field coord;field rw;word(address coord x);word(digits rw(extent x))])o) /\ n<=3*rw+5*coord+2*w+12.
Proof. destruct x as[l|j l];intros[Fit Id].
 - destruct(@bounded A rw w l [] (c GotLengthGuard[field coord;o])Fit)as[a[L AC]];rewrite app_nil_r in L.
   destruct(@resize A coord [] (word(repeat false coord))(c(Ordinal false)[field rw;word(digits rw l);o]))as[t[R TC]].
   rewrite RadixSeedFeed.resized_empty,prefix_word in R.
   exists(S(a+S((2*coord+1)+S(t+1))));split.
   + eapply U.fire;[reflexivity|];eapply U.join;[exact L|];eapply U.fire;[reflexivity|];eapply U.join;[apply blank|];eapply U.fire;[reflexivity|];eapply U.join;[exact R|];unfold address,place_of,RadixLevelGather.bits;rewrite !RadixGatherSeed.digits_zero;apply U.once;reflexivity.
   + cbn [length]in TC;lia.
 - destruct(@bounded A rw w l [] (c GotLengthWindow[raw(digits w j);field coord;o])Fit)as[a[L AC]];rewrite app_nil_r in L.
   destruct(@bounded A coord w j (repeat false coord)(c(Ordinal true)[field rw;word(digits rw l);o])Id)as[t[R TC]].
   exists(S(a+S((2*coord+1)+S(t+1))));split.
   + eapply U.fire;[reflexivity|];eapply U.join;[exact L|];eapply U.fire;[reflexivity|];eapply U.join;[apply blank|];eapply U.fire;[reflexivity|];eapply U.join;[exact R|];unfold address,place_of,RadixLevelGather.bits;rewrite RadixGatherSeed.digits_zero;apply U.once;reflexivity.
   + lia. Qed.
Fixpoint chain {A:Set}(xs:list(term symbol A)):=match xs with []=>e|x::ys=>branch x(chain ys)end.
Definition ask {A:Set} coord h half i x:term symbol A:=d QLeaf[word(address coord x);bit half(word(digits h i))].
Definition lenpair {A:Set}rw(lr:pairing):term symbol A:=branch(lane(word(digits rw(extent(fst lr)))))(lane(word(digits rw(extent(snd lr))))).
Fixpoint queries {A:Set} coord h i xs:list(term symbol A):=match xs with []=>[]|(l,r0)::tl=>ask coord h false i l::ask coord h true i r0::queries coord h(S i)tl end.
Definition lenses {A:Set}rw xs:=map(@lenpair A rw)xs.
Lemma queries_length {A:Set}coord h xs:forall i,length(@queries A coord h i xs)=2*length xs.
Proof. induction xs as[|[l r0] xs IH];intro i;cbn;[reflexivity|rewrite IH;lia]. Qed.
Theorem scan {A:Set} w coord rw h xs:Forall(ok w)xs->forall i(o:term symbol A),exists n,
 run(equation(roots w xs)(c Scan[word(digits h i);field coord;field rw;o]))n
 (equation(r Rows[field coord;field rw;chain(queries coord h i xs);chain(lenses rw xs)])o) /\
 n<=(length xs+1)*(6*rw+10*coord+4*w+2*h+31).
Proof. intro Fit;induction Fit as[|[l r0] xs [L R] T IH];intros i o.
 - exists(S(S(length(digits h i))+1));split;[eapply U.fire;[reflexivity|];eapply U.join;[apply drop|apply U.once;reflexivity]|rewrite digits_length;cbn[length];lia].
 - set(ql:=@ask A coord h false i l);set(qr:=@ask A coord h true i r0);set(lp:=@lenpair A rw(l,r0));set(ret:=c Rejoin[ql;qr;lp;o]).
   destruct(IH(S i)ret)as[k[Next K]].
   set(rcont:=c GrabRight[ql;word(digits rw(extent l));word(digits h i);word(digits h(S i));roots w xs;o]).
   destruct(@convert A w coord rw r0 rcont R)as[y[Right Y]].
   set(lcont:=c GrabLeft[word(digits h i);word(digits h i);word(digits h(S i));root w r0;roots w xs;o]).
   destruct(@convert A w coord rw l lcont L)as[x[Left X]].
   set(copyout:=c NextWord[root w l;root w r0;roots w xs;field coord;field rw;o]).
   pose proof(@next_index A h i true copyout)as Nm;replace(i+Nat.b2n true)with(S i)in Nm by(cbn;lia).
   exists(S((2*h+1)+S(x+S(y+S(k+1)))));split.
   + eapply U.fire;[reflexivity|];eapply U.join;[exact Nm|];eapply U.fire;[reflexivity|];eapply U.join;[exact Left|];eapply U.fire;[reflexivity|];eapply U.join;[exact Right|];eapply U.fire;[reflexivity|];eapply U.join;[exact Next|apply U.once;reflexivity].
   + cbn[length];nia. Qed.
Print Assumptions convert.
Print Assumptions scan.
