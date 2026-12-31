From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget PRAMBorrow RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryFileRows RadixOrdinaryFileExpr RadixOrdinaryPiFacts.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryGuardOps RadixOrdinaryGuardHost RadixOrdinaryJobHost RadixOrdinaryPiSteps RadixOrdinaryPiRun RadixOrdinaryDispatchRun RadixOrdinaryDecideNative RadixOrdinaryDecisionRun RadixOrdinaryStageRun RadixOrdinaryExprRun.
From PTSrk.ExplicitPTS Require Projection.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive classifier:=Shift(local:bool)(j:list bool)(a:reference)|Product(a b:reference)|Applied(a v:reference)|Literal(a:reference)(spare:list bool).
Definition physical w f rs s:=let r:=row w f rs in match s with Shift local j a=>RadixOrdinaryStageRun.Weaken local j(r a)|Product a b=>RadixOrdinaryStageRun.Product(r a)(r b)|Applied a v=>RadixOrdinaryStageRun.Substitute(r a)(r v)|Literal a spare=>RadixOrdinaryStageRun.Erase(r a)spare end.
Definition has_type s:=match s with Shift _ j a=>ClosedTarget.lift(number j)0(meaning a)|Product a b=>ClosedTarget.node prod_tag(meaning a)(meaning b)|Applied a v=>ClosedTarget.substitute 0(meaning v)(meaning a)|Literal a _=>meaning a end.
Definition references ts w s:=match s with Shift _ j a=>located ts a /\length j=w|Product a b|Applied a b=>located ts a /\located ts b|Literal a spare=>located ts a /\length spare<=w end.
Definition quick s b:=match s,b with Product _ _,At _|Literal _ _,At _=>true|Shift _ _ _,At a=>RadixArgumentSites.flag(AdaptiveMarker.embed(meaning a))|_,_=>false end.
Definition allowance f s b:=if quick s b then 54*f+91 else RadixOrdinaryGuardOps.bitcost f(ClosedTarget.size(value b)).
Definition standard w f ts m rs ids synth:=safe f ts /\room f ts /\RadixInternKeys.valid f m rs /\RadixOrdinaryLookup.faithful ts f rs ids /\RadixOrdinaryLookup.exact_names ts ids /\RadixOrdinaryGuardOps.shape w f(RadixOrdinaryRecords.bank f ts)synth.
Lemma certified w f ts m rs ids synth e:standard w f ts m rs ids synth->locations ts e->RadixOrdinaryGuardOps.well f(RadixOrdinaryRecords.bank f ts)(expr w f rs e)(value e).
Proof. intros[S[R[G[A[N F]]]]] L;destruct(@expression_fields w f rs ts e S R L)as[D[Ft[W V]]];split;[exact D|];split;[exact Ft|];split;[apply(@full_ids w f m rs ts ids e G A L)|auto]. Qed.
Definition begun {U:Set} w f rs s b synth t z(o:term RadixOrdinaryJobHost.label U):=RadixOrdinaryGuardHost.start(physical w f rs s)(expr w f rs b)synth t z o.
Definition middle {U:Set} w f rs s b synth t z(o:term RadixOrdinaryJobHost.label U):=RadixOrdinaryGuardHost.chosen(physical w f rs s)(expr w f rs b)synth t z o.
Definition done_ {U:Set} bit synth t z(o:term RadixOrdinaryJobHost.label U):=RadixOrdinaryPiSteps.out bit(RadixOrdinaryPiSteps.store synth)(RadixOrdinaryPiSteps.store t)(RadixOrdinaryPiSteps.store z)o.
Lemma shifted {U:Set} w f ts m rs ids synth t z local j a b(o:term RadixOrdinaryJobHost.label U):standard w f ts m rs ids synth->located ts a->length j=w->locations ts b->exists bit d,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(middle w f rs(Shift local j a)b synth t z o)d d(done_ bit synth t z o) /\(bit=true<->has_type(Shift local j a)=value b) /\d<=allowance f(Shift local j a)b.
Proof. intros Banks A J B;pose proof Banks as Facts;destruct Facts as[S[R[G[Align[Names Sh]]]]];
 assert(Wa:RadixOrdinaryGuardOps.well f(RadixOrdinaryRecords.bank f ts)(expr w f rs(At a))(meaning a))by(eapply certified;[exact Banks|exact A]);
 assert(Wb:RadixOrdinaryGuardOps.well f(RadixOrdinaryRecords.bank f ts)(expr w f rs b)(value b))by(eapply certified;[exact Banks|exact B]);
 set(target:=expr w f rs b);set(src:=expr w f rs(At a));set(s:=physical w f rs(Shift local j a));unfold middle;fold target s;destruct(RadixOrdinaryExprRun.known_closed target)eqn:Closed.
 - destruct b as[h|h k];[|discriminate];set(x:=row w f rs a);set(y:=row w f rs h);pose proof (proj2(proj2(proj2(proj2 Sh))))as Span;
   set(extra:=[@RadixOrdinaryDecideNative.word unit j]);assert(Garbage:Forall(RadixOrdinaryDecideNative.light f)extra)by(constructor;[apply RadixOrdinaryDecideNative.light_word;lia|constructor]);
   destruct(@RadixOrdinaryGuardOps.direct_compare unit f(RadixOrdinaryRecords.bank f ts)synth t z extra x y(meaning a)(meaning h)(var tt)Garbage ltac:(cbn[length extra];lia)Wa Wb)as[yes[d[Go[Law Bound]]]];
   exists yes,d;split;[apply RadixOrdinaryGuardHost.completed;unfold s,physical,RadixOrdinaryDispatchRun.chosen;cbv zeta;fold target;rewrite Closed;exact Go|];
   split;[rewrite Law;unfold x,y;rewrite (@semantic w f m rs ts ids a h G Align Names A B);apply iff_sym,PRAMBorrow.weakening_at_closed_target;exact(@known w f rs(At h)Closed)|unfold allowance;change(RadixArgumentSites.flag(AdaptiveMarker.embed(meaning h))=true) in Closed;cbn [quick];rewrite Closed;lia].
 - assert(Fit:RadixOrdinaryDecisionRun.jfit f(Some j))by(change(length j+5=f);destruct Sh as[_[_[_[_ Gf]]]];lia);
   destruct(@RadixOrdinaryGuardOps.slow_compare unit w f(RadixOrdinaryRecords.bank f ts)synth t z(Some j)src target(meaning a)(value b)(var tt)Sh Fit Wa Wb)as[yes[d[Run[Law Bound]]]];
   exists yes,d;split;[apply RadixOrdinaryGuardHost.completed;unfold s,physical,RadixOrdinaryDispatchRun.chosen;cbv zeta;fold target;rewrite Closed;exact Run|];
   split;[exact Law|unfold allowance;assert(Q:quick(Shift local j a)b=false)by(destruct b;exact Closed);now rewrite Q]. Qed.
Lemma applied {U:Set} w f ts m rs ids synth t z a v b(o:term RadixOrdinaryJobHost.label U):standard w f ts m rs ids synth->located ts a->located ts v->locations ts b->exists bit d,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(middle w f rs(Applied a v)b synth t z o)d d(done_ bit synth t z o) /\(bit=true<->has_type(Applied a v)=value b) /\d<=allowance f(Applied a v)b.
Proof. intros Banks A V B;pose proof(@certified w f ts m rs ids synth(At a)Banks A)as Wa;pose proof(@certified w f ts m rs ids synth(At v)Banks V)as Wv;pose proof(@certified w f ts m rs ids synth b Banks B)as Wb;
 destruct Banks as[_[_[_[_[_ Sh]]]]];
 destruct(@RadixOrdinaryGuardOps.beta_compare unit w f(RadixOrdinaryRecords.bank f ts)synth t z(expr w f rs(At a))(expr w f rs(At v))(expr w f rs b)(meaning a)(meaning v)(value b)(var tt)Sh Wa Wv Wb)as[yes[d[Go[Law Bound]]]];
 exists yes,d;split;[apply RadixOrdinaryGuardHost.completed;exact Go|];split;[exact Law|destruct b;exact Bound]. Qed.
Lemma literal {U:Set} w f ts m rs ids synth t z a spare b(o:term RadixOrdinaryJobHost.label U):standard w f ts m rs ids synth->located ts a->locations ts b->exists bit d,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(middle w f rs(Literal a spare)b synth t z o)d d(done_ bit synth t z o) /\(bit=true<->has_type(Literal a spare)=value b) /\d<=allowance f(Literal a spare)b.
Proof. intros Banks A B;pose proof(@certified w f ts m rs ids synth(At a)Banks A)as Wa;pose proof(@certified w f ts m rs ids synth b Banks B)as Wb;destruct Banks as[_[_[G[Align[Names Sh]]]]];destruct b as[h|h k].
 - destruct(@RadixOrdinaryGuardOps.direct_compare unit f(RadixOrdinaryRecords.bank f ts)synth t z[](row w f rs a)(row w f rs h)(meaning a)(meaning h)(var tt)(Forall_nil _)ltac:(cbn;lia)Wa Wb)as[yes[d[Go[Law Bound]]]];
   exists yes,d;split;[apply RadixOrdinaryGuardHost.completed;exact Go|];split;[rewrite Law;exact(@semantic w f m rs ts ids a h G Align Names A B)|cbn[allowance quick];lia].
 - destruct(@RadixOrdinaryGuardOps.slow_compare unit w f(RadixOrdinaryRecords.bank f ts)synth t z None(expr w f rs(At a))(expr w f rs(Pi h k))(meaning a)(value(Pi h k))(var tt)Sh I Wa Wb)as[yes[d[Go[Law Bound]]]];
   exists yes,d;split;[apply RadixOrdinaryGuardHost.completed;exact Go|];split;[cbn[RadixOrdinaryDecisionRun.shift_value]in Law;now rewrite Projection.lift_zero in Law|exact Bound]. Qed.
(* The product-vs-product branch compares the materialized virtual targets, whose size is charged to the inline annotation. *)
Lemma virtual {U:Set} w f ts m rs ids synth t z a v b c(o:term RadixOrdinaryJobHost.label U):standard w f ts m rs ids synth->located ts a->located ts v->locations ts(Pi b c)->exists bit d,
 RadixBackendWire.path RadixOrdinaryJobHost.pos RadixOrdinaryJobHost.table(middle w f rs(Product a v)(Pi b c)synth t z o)d d(done_ bit synth t z o) /\(bit=true<->has_type(Product a v)=value(Pi b c)) /\d<=allowance f(Product a v)(Pi b c).
Proof. intros Banks A V B;pose proof(@certified w f ts m rs ids synth(Pi a v)Banks(conj A V))as Wa;pose proof(@certified w f ts m rs ids synth(Pi b c)Banks B)as Wb;destruct Banks as[_[_[_[_[_ Sh]]]]];
 destruct(@RadixOrdinaryGuardOps.slow_compare unit w f(RadixOrdinaryRecords.bank f ts)synth t z None(expr w f rs(Pi a v))(expr w f rs(Pi b c))(value(Pi a v))(value(Pi b c))(var tt)Sh I Wa Wb)as[yes[d[Go[Law Bound]]]];
 exists yes,d;split;[apply RadixOrdinaryGuardHost.completed;exact Go|];split;[cbn[RadixOrdinaryDecisionRun.shift_value]in Law;now rewrite Projection.lift_zero in Law|exact Bound]. Qed.
