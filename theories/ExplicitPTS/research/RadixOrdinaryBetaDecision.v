From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU Intervals ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryDecide RadixOrdinaryDecideNative RadixOrdinaryDecisionRun.
From PTSrk.ExplicitPTS.research Require AdaptiveMarker RadixOrdinaryGuardMath.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition beta_ready {U:Set} a v b p r q synth final extras:=clear extras(word p)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word q;@c U Count[c Apply[packet v;word r];packet a;packet b;store synth;final]]).
Definition limited v r q:=if number r<=?number q then v else RadixOrdinaryMaterialRun.Reserved r.
Definition order_args {U:Set} a v b r q synth final:=sub_ r q(@c U ArgOrder[packet a;packet v;packet b;store synth;final]).
Lemma argument_gate {U:Set} f a v b r q synth(final:term label U):length r=f->length q=f->fit f v->
 exists d,RadixBackendWire.path pos table(order_args a v b r q synth final)d d(enter_beta(word(repeat false f))(packet a)(packet(limited v r q))(packet b)(store synth)final) /\ d<=10*f+16.
Proof. intros R Q V;set(df:=difference r q);assert(W:length df=f)by(unfold df;rewrite dwidth by lia;exact R);
 assert(Cr:light f(@word U r))by(apply light_word;lia);assert(Cq:light f(@word U q))by(apply light_word;lia);pose proof(@packet_clean U f v V)as Cv;
 pose proof(@subtract U r q(c ArgOrder[packet a;packet v;packet b;store synth;final])ltac:(lia))as S;
 set(cont:=c GoBeta[packet a;packet(limited v r q);packet b;store synth;final]);
 assert(F:RadixBackendWire.path pos table(equation(word df)(c(Field false)[cont]))(1+2*length df)(1+2*length df)(equation(c Made[word(repeat false f)])cont)).
 { rewrite <- W;apply field. }
 destruct(Nat.leb_spec0(number r)(number q))as[Small|Large].
 - assert(Law:limited v r q=v)by(unfold limited;now rewrite (proj2(Nat.leb_le _ _)Small));
   destruct(@empty_clear U f[word r;word q]ltac:(lights)(word df)(c(Field false)[cont]))as[d[Cl Cost]];
   eexists;split;[eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link with(h:=clear [word r;word q](word df)(c(Field false)[cont]));[unfold returned,cont;rewrite Law;destruct(Nat.compare_spec(number r)(number q));try lia;fire|];eapply RadixBackendWire.link;[exact Cl|];eapply RadixBackendWire.link;[exact F|fire]|cbn[length]in Cost;lia].
 - assert(Gt:number q<number r)by lia;assert(Law:limited v r q=RadixOrdinaryMaterialRun.Reserved r)by(unfold limited;now rewrite (proj2(Nat.leb_gt _ _)Gt));
   destruct(@empty_clear U f[packet v;word q]ltac:(lights)(word df)(c(Field false)[cont]))as[d[Cl Cost]];
   eexists;split;[eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link with(h:=clear [packet v;word q](word df)(c(Field false)[cont]));[unfold returned,cont;rewrite Law,pack_fresh,(proj2(Nat.compare_gt_iff _ _)Gt);fire|];eapply RadixBackendWire.link;[exact Cl|];eapply RadixBackendWire.link;[exact F|fire]|cbn[length]in Cost;lia]. Qed.
Lemma limited_law f rs v y z r q:length r=f->number r=ClosedTarget.size y->number q=ClosedTarget.size z->
 RadixOrdinaryMaterialRun.describes f rs v(AdaptiveMarker.embed y)->RadixOrdinaryMaterialRun.describes f rs(limited v r q)(RadixOrdinaryGuardMath.choose_argument y z).
Proof. intros R Ry Qz V;unfold limited,RadixOrdinaryGuardMath.choose_argument;rewrite Ry,Qz;destruct(ClosedTarget.size y<=?ClosedTarget.size z);[exact V|apply RadixOrdinaryMaterialRun.Fresh,R]. Qed.
Theorem selected_beta {U:Set} f rs synth t z a v b body arg target p r q extras(o:term label U):
 RadixRAMBuild.registered f rs synth->Forall(RadixBackendIndexed.uniform f)rs->length rs+1<2^f->0<f->
 RadixOrdinaryMaterialRun.describes f rs a(AdaptiveMarker.embed body)->RadixOrdinaryMaterialRun.describes f rs v(AdaptiveMarker.embed arg)->RadixOrdinaryMaterialRun.describes f rs b(AdaptiveMarker.embed target)->
 fit f a->fit f v->fit f b->length p=f->length r=f->length q=f->number p=ClosedTarget.size body->number r=ClosedTarget.size arg->number q=ClosedTarget.size target->Forall(light f)extras->
 exists bit d,RadixBackendWire.path pos table(beta_ready a v b p r q synth(end_ t z o)extras)d d(restored bit synth t z o) /\
 (bit=true<->ClosedTarget.substitute 0 arg body=target) /\d<=(length extras+30)*(2*f+5)+(ClosedTarget.size target+4)*(246*f+460).
Proof. intros Reg Width Cap Wp A V B Fa Fv Fb L R Q Pb Ra Qt All;set(fin:=end_ t z o);set(df:=difference p q);set(k:=number p?=number q);
 set(after_:=equation(c Apply[packet v;word r])(c(After k)[word df;word p;word q;packet a;packet b;store synth;fin]));
 destruct(@empty_clear U f extras All(word p)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word q;c Count[c Apply[packet v;word r];packet a;packet b;store synth;fin]]))as[d[E Ce]];
 assert(Begin:RadixBackendWire.path pos table(beta_ready a v b p r q synth fin extras)(d+((3*length p+2)+1))(d+((3*length p+2)+1))after_).
 { eapply RadixBackendWire.link;[exact E|];eapply RadixBackendWire.link;[apply subtract;lia|unfold after_,returned,k;destruct(number p?=number q);fire]. }
 assert(Ld:length df=f)by(unfold df;rewrite dwidth by lia;exact L);
 assert(Cdf:light f(@word U df))by(apply light_word;lia);assert(Cp:light f(@word U p))by(apply light_word;lia);assert(Cq:light f(@word U q))by(apply light_word;lia);assert(Cr:light f(@word U r))by(apply light_word;lia);
 pose proof(@packet_clean U f a Fa)as Ca;pose proof(@packet_clean U f b Fb)as Cb;pose proof(@packet_clean U f v Fv)as Cv;
 destruct(Nat.leb_spec0(number p)(number q))as[Sm|Big].
 - destruct(@empty_clear U f[word df;word p]ltac:(lights)(word r)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word q;c ArgOrder[packet a;packet v;packet b;store synth;fin]]))as[h[Cl Ch]];
   destruct(@argument_gate U f a v b r q synth fin R Q Fv)as[g[Gate Cg]];
   pose proof(@limited_law f rs v arg target r q R Ra Qt V)as Va;
   destruct(@beta_net U f rs synth a(limited v r q)b(AdaptiveMarker.embed body)(RadixOrdinaryGuardMath.choose_argument arg target)(AdaptiveMarker.embed target)fin Reg Width Cap Wp A Va B)as[yes[n[Run[Law Cost]]]];
   destruct(@RadixOrdinaryGuardMath.bounded_substitution body arg target 0)as[Equiv Bound];rewrite !AdaptiveMarker.size_embed in Cost;
   eexists yes,_;split;[eapply RadixBackendWire.link;[exact Begin|];eapply RadixBackendWire.link;[unfold after_,k;destruct(Nat.compare_spec(number p)(number q));try lia;fire|];eapply RadixBackendWire.link;[exact Cl|];eapply RadixBackendWire.link;[exact Gate|];eapply RadixBackendWire.link;[exact Run|fire]|split;[tauto|cbn[length]in Ch;nia]].
 - assert(Large:(number p?=number q)=Gt)by(apply Nat.compare_gt_iff;lia);destruct(@empty_clear U f[packet v;word r;word df;word p;word q;packet a;packet b]ltac:(lights)(checked false(store synth))fin)as[h[Cl Ch]];
   eexists false,_;split;[eapply RadixBackendWire.link;[exact Begin|];eapply RadixBackendWire.link;[unfold after_,k;rewrite Large;fire|];eapply RadixBackendWire.link;[exact Cl|fire]|split;[split;[discriminate|intro Eq;pose proof(RadixOrdinaryGuardMath.body_lower body 0 arg);rewrite Eq in *;lia]|cbn[length]in Ch;nia]]. Qed.
Print Assumptions selected_beta.
