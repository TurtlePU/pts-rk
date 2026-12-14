From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryHost RadixOrdinarySteps RadixOrdinaryFlow RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryBudget RadixJointNames RadixJointNameHost RadixSpanBank RadixInternBank RadixInternKeys RadixOrdinaryLift RadixArgumentFlow RadixJointBounds.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition calc s:=joint(RadixJointNameHost.Calc s).
Definition carried {U:Set} w ts(d n k o:term label U):=node(joint(RadixJointNameHost.C RadixJointNameHost.Saved))[data w ts;d;n;k;o].
Definition result {U:Set} f ts m rr ids(k:term label U):=graft calc(fun _:unit=>k)
 (equation(RadixSpanWalk.c RadixSpanWalk.Located[RadixSpanBank.store m;RadixSpanWalk.words rr;RadixSpanWalk.words ids;RadixSpanWalk.word(digits f 0);RadixSpanWalk.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts));RadixSpanWalk.ranges(map(RadixSpanBank.interval_at f)(RadixSpanBank.sites 0 ts))])(var tt)).
Lemma calc_active p n g:RadixSpanWalk.table p n=Some g->table(calc p)(calc n)=Some(place calc g).
Proof. intro H;pose proof(RadixJointNameHost.run_table p n)as E;rewrite H in E;cbn [option_map]in E;pose proof(@j_active _ _ _ E)as R;now rewrite place_twice in R. Qed.
Lemma token_data {U V:Set} w ts(f:U->term label V):sub_term f(rename joint(@RadixJointNames.old U w ts))=data w ts.
Proof. unfold RadixJointNames.old;rewrite rename_twice;change(fun s=>joint(RadixJointNameHost.Input s))with ars;apply data_ground. Qed.
Definition target {U:Set} xs:=rename calc(@RadixSpanWalk.words U xs).
Definition dest {U:Set} xs:=rename calc(@RadixSpanWalk.word U xs).
Lemma dground {U V:Set} bs(f:U->term label V):sub_term f(rename calc(@RadixSpanWalk.word U bs))=dest bs.
Proof. induction bs;[reflexivity|]. change(node(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.K(RadixSpanWalk.P.Bit a))))))[sub_term f(rename calc(RadixSpanWalk.word bs))]=node(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.K(RadixSpanWalk.P.Bit a))))))[dest bs]);now rewrite IHbs. Qed.
Lemma tground {U V:Set} xs(f:U->term label V):sub_term f(rename calc(@RadixSpanWalk.words U xs))=target xs.
Proof. induction xs;[reflexivity|change(node(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.C RadixSpanWalk.S.Cons)))))[sub_term f(rename calc(RadixSpanWalk.word a));sub_term f(rename calc(RadixSpanWalk.words xs))]=node(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.C RadixSpanWalk.S.Cons)))))[dest a;target xs]);now rewrite dground,IHxs]. Qed.
Theorem classify {U:Set} w ts(d n k o:term label U):let f:=S(S w)in let text:=RadixInternBank.source ts in let sites:=RadixSpanBank.sites 0 ts in
 text<>[]->length text<2^f->Forall(fun z=>token_word z<2^f)text->exists m rs rr ids cost,
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))sites)ids /\
 (forall i j t p u s a b,nth_error sites i=Some(t,p)->nth_error sites j=Some(u,s)->nth_error ids i=Some a->nth_error ids j=Some b->(a=b<->t=u)) /\
 RadixBackendWire.path pos table(equation(data w text)(a(RadixArgumentHost.New RadixArgumentHost.Finish)[d;n;k;o]))cost cost(result f ts m rr ids(carried w text d n k o)) /\ cost<=(36*f+48)*length text+2*f+11.
Proof. intros f text sites NZ Cap Safe;destruct(@RadixSpanBank.source unit w ts Cap Safe(var tt))as(m&rs&rr&ids&g&Good&Roots&All&Exact&End&Cost);
 fold text f in End,Cost;set(hold:=carried w text d n k o);pose proof(@RadixOrdinaryLift.active _ _ _ _ calc(fun _:unit=>hold)RadixSpanWalk.pos pos RadixSpanWalk.table table(fun _=>eq_refl)calc_active _ _ _ _ End)as Names.
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>hold)(rename calc(RadixSpanWalk.words(map(RadixJointNames.field w)text))))(node(calc(RadixSpanWalk.K(RadixSpanWalk.B.C RadixSpanWalk.B.Walk)))[sub_term(fun _:unit=>hold)(rename calc(RadixSpanWalk.word(digits f 0)));node(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.C RadixSpanWalk.S.Nil)))))[ ];node(calc(RadixSpanWalk.C RadixSpanWalk.Launch))[node(calc(RadixSpanWalk.C RadixSpanWalk.Index))[hold]]]))g g(result f ts m rr ids hold))in Names;rewrite tground,dground in Names.
 destruct text as[|z rest];[contradiction|];destruct(@RadixJointNames.launch (term label U) w z rest(var d)(var n)(var k)(var o))as[h[Run Bound]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ joint(fun v:term label U=>v)RadixJointNameHost.pos pos RadixJointNameHost.table table(fun _=>eq_refl)j_active _ _ _ _ Run)as Prep;
 unfold graft,RadixJointNames.entry in Prep;cbn [place sub_graph RadixJointNameHost.c RadixJointNameHost.sc RadixJointNameHost.vc rename sub_term map]in Prep;rewrite !token_data in Prep;
 unfold RadixJointNames.target,RadixJointNames.dst in Prep;rewrite !rename_twice in Prep;change(fun s=>joint(RadixJointNameHost.Calc s))with calc in Prep;rewrite tground,dground in Prep;
 exists m,rs,rr,ids,(h+g);split;[exact Good|];split;[exact Roots|];split;[exact All|];split;[exact Exact|];split;[eapply RadixBackendWire.link;[exact Prep|exact Names]|fold f in Bound;nia]. Qed.
Definition trees lib x:=map RadixArgumentLayout.term(RadixOrdinaryBudget.roots lib x).
Lemma spelled lib x:RadixInternBank.source(trees lib x)=RadixArgumentLayout.text(RadixOrdinaryBudget.roots lib x).
Proof. unfold RadixInternBank.source,trees,RadixArgumentLayout.text;rewrite flat_map_concat_map,map_map,<-flat_map_concat_map;reflexivity. Qed.
Definition hold {U:Set} w mode x lib(h bank o:term label U):=let rs:=RadixOrdinaryBudget.roots lib x in let n:=RadixOrdinaryForest.count x in
 carried w(RadixArgumentLayout.text rs)(dir w(rev(RadixArgumentLayout.directory rs 0)))(bytes(digits w n))(bytes(digits w(RadixArgumentLayout.total rs)))(cc Saved[bytes(digits w n);cc(Hold mode)[src x;h;bank;o]]).
Lemma roots_app lib:forall i l r,RadixArgumentLayout.roots lib i(l++r)=RadixArgumentLayout.roots lib i l++r.
Proof. induction lib;intros i l r;cbn [RadixArgumentLayout.roots];rewrite ?IHlib,?RadixArgumentLayout.side_app;reflexivity. Qed.
Lemma nonempty lib x:RadixArgumentLayout.text(RadixOrdinaryBudget.roots lib x)<>[].
Proof. unfold RadixOrdinaryBudget.roots;change([RadixOrdinaryForest.project x 0])with([]++[RadixOrdinaryForest.project x 0]);rewrite roots_app;unfold RadixArgumentLayout.text;rewrite flat_map_app;intro H;apply app_eq_nil in H as[_ E];cbn [flat_map]in E;apply app_eq_nil in E as[E _];destruct(RadixArgumentLayout.term (RadixOrdinaryForest.project x 0));discriminate. Qed.
Theorem ordinary_classes {U:Set} w b mode x lib(h bank o:term label U):logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->b<w->2<=w->2*RadixOrdinaryForest.count x<=2^w->
 let f:=S(S w) in let ts:=trees lib x in let sites:=RadixSpanBank.sites 0 ts in exists m rs rr ids d,
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))sites)ids /\
 (forall i j t p u s a b,nth_error sites i=Some(t,p)->nth_error sites j=Some(u,s)->nth_error ids i=Some a->nth_error ids j=Some b->(a=b<->t=u)) /\
 RadixBackendWire.path pos table(input w mode(drawing x)h bank o)d d(result f ts m rr ids(hold w mode x lib h bank o)) /\d<=4*agents(@drawing U x)+(23*w+2*b+80+2*(36*f+48))*RadixOrdinaryForest.count x+7*w+30+2*f+11.
Proof. intros Eq Width Scope Gap Two Cap f ts sites;set(es:=RadixOrdinaryBudget.roots lib x);set(n:=RadixOrdinaryForest.count x).
 assert(Sp:RadixInternBank.source ts=RadixArgumentLayout.text es)by apply spelled.
 assert(Len:S(length(RadixInternBank.source ts))<=2*n)by(rewrite Sp,RadixArgumentLayout.text_length;apply RadixOrdinaryBudget.capacity,Eq).
 assert(Valid:Forall(RadixArgumentWidths.valid b)es).
 { unfold es,RadixOrdinaryBudget.roots;apply RadixArgumentWidths.all_fit;[eapply RadixArgumentWidths.bounds_file;[exact Eq|exact Width|exact Scope]|constructor;[apply RadixOrdinaryForest.width;eapply RadixOperandTokenSafe.shape_width;[exact Width|lia]|constructor]]. }
 assert(Safe:Forall(fun z=>token_word z<2^f)(RadixInternBank.source ts)).
 { rewrite Sp;clear -Valid Gap Two;unfold RadixArgumentLayout.text;induction Valid as[|q qs Fit Tail IH];cbn[flat_map];[apply Forall_nil|apply Forall_app;split;[exact(@RadixJointBounds.argument_words w b q Gap Two Fit)|exact IH]]. }
 destruct(@RadixOrdinaryFlow.words U w b mode x lib h bank o Eq Width Scope ltac:(lia) Cap)as[a0[Run Cost]];
 set(park:=cc Saved[bytes(digits w n);cc(Hold mode)[src x;h;bank;o]]).
 destruct(@classify U w ts(dir w(rev(RadixArgumentLayout.directory es 0)))(bytes(digits w n))(bytes(digits w(RadixArgumentLayout.total es)))park ltac:(rewrite Sp;apply nonempty) ltac:(unfold n in Len;cbn [Nat.pow];lia)Safe)as(m&rs&rr&ids&e&Good&Roots&All&Exact&End&Bound);
 exists m,rs,rr,ids,(a0+e);split;[exact Good|];split;[exact Roots|];split;[exact All|];split;[exact Exact|];split;[rewrite Sp in End;eapply RadixBackendWire.link;[exact Run|exact End]|fold f in Bound;unfold n in Len;nia]. Qed.
Print Assumptions ordinary_classes.
