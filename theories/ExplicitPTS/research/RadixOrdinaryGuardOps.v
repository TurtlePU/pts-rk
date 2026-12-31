From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU RAMPortGraph Intervals ClosedTarget PRAMBorrow.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryDecide RadixOrdinaryDecideNative RadixOrdinaryDecisionRun RadixOrdinaryBetaDecision RadixOrdinaryDispatchRun.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryRecords RadixOrdinaryGuardMath AdaptiveMarker.
From PTSrk.ExplicitPTS Require Projection.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition well f rs e x:=RadixOrdinaryMaterialRun.describes f rs(RadixOrdinaryExprRun.material e)(AdaptiveMarker.embed x) /\fit f(RadixOrdinaryExprRun.material e) /\id_fit f e /\length(width_word e)=f /\number(width_word e)=ClosedTarget.size x.
Definition shape w f rs synth:=RadixRAMBuild.registered f rs synth /\Forall(RadixBackendIndexed.uniform f)rs /\length rs+1<2^f /\0<f /\w+5=f.
Definition one:=RadixOrdinaryExprRun.One.
Definition bitcost f sz:=(sz+4)*(246*f+460)+36*(2*f+5).
Lemma slow_compare {U:Set} w f rs synth t z j a b x y(o:term label U):shape w f rs synth->jfit f j->well f rs a x->well f rs b y->exists bit d,
 RadixBackendWire.path pos table(ready j(RadixOrdinaryExprRun.material a)(RadixOrdinaryExprRun.material b)(width_word a)(width_word b)synth(end_ t z o)[idterm a;idterm b])d d(restored bit synth t z o) /\
 (bit=true<->ClosedTarget.lift(shift_value j)0 x=y) /\d<=bitcost f(ClosedTarget.size y).
Proof. intros[R[W[C[P G]]]]J[A[Fa[Ia[Pa Na]]]][B[Fb[Ib[Pb Nb]]]];
 destruct(@selected_shift U f rs synth t z j(RadixOrdinaryExprRun.material a)(RadixOrdinaryExprRun.material b)(AdaptiveMarker.embed x)(AdaptiveMarker.embed y)(width_word a)(width_word b)[idterm a;idterm b]o R W C P A B Fa Fb J Pa Pb ltac:(now rewrite AdaptiveMarker.size_embed)ltac:(now rewrite AdaptiveMarker.size_embed)ltac:(constructor;[apply id_clean,Ia|constructor;[apply id_clean,Ib|constructor]]))as[yes[d[Run[Law Cost]]]];
 exists yes,d;split;[exact Run|];split;[rewrite Law,<-RadixOrdinaryRecords.lift_rename;split;[intro E;apply(f_equal(AdaptiveMarker.fill y))in E;now rewrite !AdaptiveMarker.fill_embed in E|now intros ->]|cbn[length]in Cost;rewrite AdaptiveMarker.size_embed in Cost;unfold bitcost;nia]. Qed.
Lemma beta_compare {U:Set} w f rs synth t z a v b x y zz(o:term label U):shape w f rs synth->well f rs a x->well f rs v y->well f rs b zz->exists bit d,
 RadixBackendWire.path pos table(beta_ready(RadixOrdinaryExprRun.material a)(RadixOrdinaryExprRun.material v)(RadixOrdinaryExprRun.material b)(width_word a)(width_word v)(width_word b)synth(end_ t z o)[idterm v;idterm a;idterm b])d d(restored bit synth t z o) /\(bit=true<->ClosedTarget.substitute 0 y x=zz) /\d<=bitcost f(ClosedTarget.size zz).
Proof. intros[R[W[C[P G]]]][A[Fa[Ia[Pa Na]]]][V[Fv[Iv[Pv Nv]]]][B[Fb[Ib[Pb Nb]]]];
 destruct(@selected_beta U f rs synth t z(RadixOrdinaryExprRun.material a)(RadixOrdinaryExprRun.material v)(RadixOrdinaryExprRun.material b)x y zz(width_word a)(width_word v)(width_word b)[idterm v;idterm a;idterm b]o R W C P A V B Fa Fv Fb Pa Pv Pb Na Nv Nb ltac:(constructor;[apply id_clean,Iv|constructor;[apply id_clean,Ia|constructor;[apply id_clean,Ib|constructor]]]))as[yes[d[Run[Law Cost]]]];
 exists yes,d;split;[exact Run|];split;[exact Law|cbn[length]in Cost;unfold bitcost;lia]. Qed.
Lemma literal_name {U:Set} a:@idterm U(one a)=single(RadixOrdinaryExprRun.identity a). Proof. reflexivity. Qed.
Lemma direct_compare {U:Set} f rs synth t z extras a b x y(o:term label U):Forall(light f)extras->length extras<=1->well f rs(one a)x->well f rs(one b)y->exists bit d,
 RadixBackendWire.path pos table(clear(extras++[packet(RadixOrdinaryExprRun.material(one a));word(width_word(one a));packet(RadixOrdinaryExprRun.material(one b));word(width_word(one b))])(idterm(one a))(c FastLeft[idterm(one b);store synth;end_ t z o]))d d(restored bit synth t z o) /\
 (bit=true<->RadixOrdinaryExprRun.identity a=RadixOrdinaryExprRun.identity b) /\d<=24*f+43.
Proof. intros All Len[A[Fa[Ia[Pa Na]]]][B[Fb[Ib[Pb Nb]]]];set(garbage:=extras++[packet(RadixOrdinaryExprRun.material(one a));word(width_word(one a));packet(RadixOrdinaryExprRun.material(one b));word(width_word(one b))]:list(term label U));
 assert(H:Forall(light f)garbage)by(unfold garbage;apply Forall_app;split;[exact All|constructor;[apply packet_clean,Fa|constructor;[apply light_word;lia|constructor;[apply packet_clean,Fb|constructor;[apply light_word;lia|constructor]]]]]);
 destruct(@direct U f(RadixOrdinaryExprRun.identity a)(RadixOrdinaryExprRun.identity b)garbage synth t z o Ia Ib H)as[yes[d[Run[Law Cost]]]];exists yes,d;split;[exact Run|];split;[exact Law|unfold garbage in Cost;rewrite length_app in Cost;cbn[length]in Cost;nia]. Qed.
Print Assumptions beta_compare.
