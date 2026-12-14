From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryDecide RadixOrdinaryDecideNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryReduceRun RadixOrdinaryShift RadixOrdinaryGuardMath RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma shift_net {U:Set} f rs t a b x y j(o:term label U):RadixRAMBuild.registered f rs t->Forall(RadixBackendIndexed.uniform f)rs->length rs+1<2^f->0<f->length j=f->
 RadixOrdinaryMaterialRun.describes f rs a x->RadixOrdinaryMaterialRun.describes f rs b y->exists yes d,
 RadixBackendWire.path pos table(enter_shift(word j)(packet a)(packet b)(store t)o)d d(equation(checked yes(store t))o) /\
 (yes=true<->ClosedTarget.lift(number j)0 x=y) /\d<=(ClosedTarget.size x+ClosedTarget.size y+3)*(62*f+109).
Proof. intros Reg Width Cap Wp J X Y;destruct(@RadixOrdinaryShift.shift_recipes unit f rs t a b x y j(var tt)Reg Width Cap Wp J X Y)as[yes[d[P Cst]]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ reduce(fun _:unit=>o)RadixOrdinaryReduce.pos pos RadixOrdinaryReduce.table table(fun _=>eq_refl)native _ _ _ _ P)as Run;
 change(RadixBackendWire.path pos table(enter_shift(sub_term(fun _:unit=>o)(rename reduce(RadixOrdinaryReduce.word j)))(sub_term(fun _:unit=>o)(packet a))(sub_term(fun _:unit=>o)(packet b))(sub_term(fun _:unit=>o)(rename reduce(RadixOrdinaryReduce.store t)))o)d d(equation(checked yes(sub_term(fun _:unit=>o)(rename reduce(RadixOrdinaryReduce.store t))))o))in Run;
 rewrite !pword,!packet_g,!pstore in Run;exists yes,d;auto. Qed.
Lemma beta_net {U:Set} f rs t a b r x y z(o:term label U):RadixRAMBuild.registered f rs t->Forall(RadixBackendIndexed.uniform f)rs->length rs+1<2^f->0<f->
 RadixOrdinaryMaterialRun.describes f rs a x->RadixOrdinaryMaterialRun.describes f rs b y->RadixOrdinaryMaterialRun.describes f rs r z->exists yes d,
 RadixBackendWire.path pos table(enter_beta(word(repeat false f))(packet a)(packet b)(packet r)(store t)o)d d(equation(checked yes(store t))o) /\
 (yes=true<->ClosedTarget.substitute 0 y x=z) /\d<=(ClosedTarget.size x+ClosedTarget.size y+ClosedTarget.size z+4)*(81*f+151).
Proof. intros Reg Width Cap Wp X Y Z;destruct(@RadixOrdinaryReduceRun.beta_recipes unit f rs t a b r x y z(var tt)Reg Width Cap Wp X Y Z)as[yes[d[P Cst]]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ reduce(fun _:unit=>o)RadixOrdinaryReduce.pos pos RadixOrdinaryReduce.table table(fun _=>eq_refl)native _ _ _ _ P)as Run;
 change(RadixBackendWire.path pos table(enter_beta(sub_term(fun _:unit=>o)(rename reduce(RadixOrdinaryReduce.word(repeat false f))))(sub_term(fun _:unit=>o)(packet a))(sub_term(fun _:unit=>o)(packet b))(sub_term(fun _:unit=>o)(packet r))(sub_term(fun _:unit=>o)(rename reduce(RadixOrdinaryReduce.store t)))o)d d(equation(checked yes(sub_term(fun _:unit=>o)(rename reduce(RadixOrdinaryReduce.store t))))o))in Run;
 rewrite !pword,!packet_g,!pstore in Run;exists yes,d;auto. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac lights:=repeat (constructor;[assumption|]);constructor.
Definition light_pack {U:Set} f r:=@light U f(packet r).
Definition single {U:Set} w:=@node label U(nm RadixOrdinaryExpr.Single)[word w].
Lemma numeq x y:length x=length y->(wheneq(number x?=number y)=true<->x=y).
Proof. intro L;destruct(Nat.compare_spec(number x)(number y))as[E|E|E];cbn[wheneq];split;intro H;try discriminate;try reflexivity;[apply RadixRAMTrie.digits_unique;auto|subst;lia|subst;lia]. Qed.
Lemma direct {U:Set} f x y discarded synth t z(o:term label U):length x=f->length y=f->Forall(light f)discarded->
 exists bit d,RadixBackendWire.path pos table(clear discarded(single x)(c FastLeft[single y;store synth;end_ t z o]))d d(restored bit synth t z o) /\
 (bit=true<->x=y) /\d<=(length discarded+5)*(2*f+3)+3*f+8.
Proof. intros L M H;set(final:=end_ t z o);set(bit:=wheneq(number x?=number y));set(remainder:=difference x y).
 destruct(@empty_clear U f discarded H(single x)(c FastLeft[single y;store synth;final]))as[d[P Cp]];
 assert(Lr:length remainder=f)by(unfold remainder;rewrite dwidth by lia;exact L);
 assert(A:light f(@word U remainder))by(apply light_word;lia);assert(B:light f(@word U x))by(apply light_word;lia);assert(D:light f(@word U y))by(apply light_word;lia);
 destruct(@empty_clear U f[word remainder;word x;word y]ltac:(lights)(checked bit(store synth))final)as[h[Q Cq]];
 pose proof(@subtract U x y(c EqDone[store synth;final])ltac:(lia))as S;
 eexists bit,_;split;[eapply RadixBackendWire.link;[exact P|];do 2(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link;[destruct(number x?=number y), (RadixRAMArithmetic.flags(subfield x y));fire|];eapply RadixBackendWire.link;[exact Q|fire]|split;[apply numeq;lia|cbn[length]in Cq;nia]]. Qed.
Definition strat {U:Set} j:=match j with None=>@c U Literal[]|Some bs=>c Displace[word bs]end.
Definition shift_value j:=match j with None=>0|Some bs=>number bs end.
Definition ready {U:Set} j a b p q synth final extras:=clear extras(word p)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word q;@c U Count[strat j;packet a;packet b;store synth;final]]).
Definition castword d j:=match j with None=>changed false d|Some bs=>changed true bs end.
Lemma cast_value d j:number(castword d j)=shift_value j.
Proof. destruct j as[b|];[apply pad5_value|apply RadixRAMBuild.initial_zero]. Qed.
Definition jfit f(j:option(list bool)):=match j with Some b=>length b+5=f|None=>True end.
Lemma cast_width f d j:length d=f->jfit f j->length(castword d j)=f.
Proof. destruct j as[b|];cbn[castword jfit changed];[rewrite length_app,repeat_length|rewrite repeat_length];lia. Qed.
Ltac countwords:=repeat match goal with H:length ?p=_|-_=>pose proof(@light_word _ _ p ltac:(lia));clear H end.
Lemma selected_shift {U:Set} f rs synth t z j a b x y p q extras(o:term label U):
 RadixRAMBuild.registered f rs synth->Forall(RadixBackendIndexed.uniform f)rs->length rs+1<2^f->0<f->
 RadixOrdinaryMaterialRun.describes f rs a x->RadixOrdinaryMaterialRun.describes f rs b y->fit f a->fit f b->jfit f j->length p=f->length q=f->number p=ClosedTarget.size x->number q=ClosedTarget.size y->Forall(light f)extras->
 exists bit d,RadixBackendWire.path pos table(ready j a b p q synth(end_ t z o)extras)d d(restored bit synth t z o) /\
 (bit=true<->ClosedTarget.lift(shift_value j)0 x=y) /\d<=(length extras+12)*(2*f+4)+(ClosedTarget.size y+2)*(125*f+223).
Proof. intros Reg Width Cap Wp X Y Fa Fb Fj L M Ps Qs All;set(final:=end_ t z o);set(df:=difference p q);
 destruct(@empty_clear U f extras All(word p)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word q;c Count[strat j;packet a;packet b;store synth;final]]))as[d[P Cp]];
 pose proof(@subtract U p q(c Count[strat j;packet a;packet b;store synth;final])ltac:(lia))as S;
 assert(Ld:length df=f)by(unfold df;rewrite dwidth by lia;exact L);
 set(k:=number p?=number q);set(pre:=equation(strat j)(c(After k)[word df;word p;word q;packet a;packet b;store synth;final]));
 assert(Begin:RadixBackendWire.path pos table(ready j a b p q synth final extras)(d+((3*length p+2)+1))(d+((3*length p+2)+1))pre)by(eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[exact S|unfold pre,returned,k;destruct(number p?=number q);fire]).
 assert(Cdf:light f(@word U df))by(apply light_word;lia);assert(Cp':light f(@word U p))by(apply light_word;lia);assert(Cq:light f(@word U q))by(apply light_word;lia);
 pose proof(@packet_clean U f a Fa)as Ca;pose proof(@packet_clean U f b Fb)as Cb;
 destruct(Nat.eq_dec(number p)(number q))as[Same|Diff].
 - assert(K:k=Eq)by(apply Nat.compare_eq_iff;exact Same);
   set(wd:=castword df j);assert(W:length wd=f)by(apply cast_width;assumption);
   destruct(@shift_net U f rs synth a b x y wd final Reg Width Cap Wp W X Y)as[yes[n[Run[Law Cost]]]];
   assert(Made:exists h,RadixBackendWire.path pos table pre h h(enter_shift(word wd)(packet a)(packet b)(store synth)final) /\ h<=11*f+17).
   { unfold pre;rewrite K;destruct j as[j|].
     - cbn[jfit]in Fj;destruct(@empty_clear U f[word df;word p;word q]ltac:(lights)(word j)(c(Field true)[c GoShift[packet a;packet b;store synth;final]]))as[h[Clear Ch]];
       eexists;split;[eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Clear|];eapply RadixBackendWire.link;[apply field|fire]|cbn[length]in Ch;lia].
     - destruct(@empty_clear U f[word p;word q]ltac:(lights)(word df)(c(Field false)[c GoShift[packet a;packet b;store synth;final]]))as[h[Clear Ch]];
       eexists;split;[eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Clear|];eapply RadixBackendWire.link;[apply field|fire]|cbn[length]in Ch;lia]. }
   destruct Made as[h[Make Ch]];eexists yes,_;split;[eapply RadixBackendWire.link;[exact Begin|];eapply RadixBackendWire.link;[exact Make|];eapply RadixBackendWire.link;[exact Run|fire]|split;[unfold wd in Law;now rewrite cast_value in Law|nia]].
 - assert(Fail:exists h,RadixBackendWire.path pos table pre h h(equation(checked false(store synth))final) /\ h<=13*f+21).
   { unfold pre;assert(N:k<>Eq)by(unfold k;now rewrite Nat.compare_eq_iff);destruct j as[j|].
     - cbn[jfit]in Fj;assert(Cj:light f(@word U j))by(apply light_word;lia);destruct(@empty_clear U f[word j;word df;word p;word q;packet a;packet b]ltac:(lights)(checked false(store synth))final)as[h[Clear Ch]];eexists;split;[eapply RadixBackendWire.link;[destruct k;try contradiction;fire|exact Clear]|cbn[length]in Ch;lia].
     - destruct(@empty_clear U f[word df;word p;word q;packet a;packet b]ltac:(lights)(checked false(store synth))final)as[h[Clear Ch]];eexists;split;[eapply RadixBackendWire.link;[destruct k;try contradiction;fire|exact Clear]|cbn[length]in Ch;lia]. }
   destruct Fail as[h[Make Ch]];eexists false,_;split;[eapply RadixBackendWire.link;[exact Begin|];eapply RadixBackendWire.link;[exact Make|fire]|split;[split;[discriminate|intro E;apply(f_equal ClosedTarget.size)in E;rewrite RadixOrdinaryGuardMath.size_lift in E;lia]|nia]]. Qed.
Print Assumptions selected_shift.
