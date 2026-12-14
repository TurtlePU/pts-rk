From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactCommon RadixCompactRecodeHost RadixCompactHost RadixCompactWidth RadixPortFallback.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** The two physical machines share the actual lookup nodes and the three
    constructors of an emitted job. Their controllers retain distinct ports. *)
Definition pin x:=match x with
 |RadixCompactCommon.Memory s=>RadixCompactHost.native s
 |RadixCompactCommon.Item r=>RadixCompactHost.row r end.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Definition read(x:RadixCompactHost.label):=match x with
 |RadixCompactListHost.Engine(RadixPoolMerge.L(RadixPoolMerge.L u))=>option_map RadixCompactCommon.Memory(RadixCompactHostBase.memory u)
 |RadixCompactListHost.Engine(RadixPoolMerge.R(RadixPoolPad.K(RadixPoolEmit.I r)))=>Some(RadixCompactCommon.Item r)
 |_=>None end.
Lemma reflected x:read(pin x)=Some x.
Proof. destruct x as[m|r];[change(option_map RadixCompactCommon.Memory(RadixCompactHostBase.memory(RadixCompactHostBase.mem m))=Some(RadixCompactCommon.Memory m));now rewrite RadixCompactHostBase.mem_ref|reflexivity]. Qed.
Lemma known x z:read x=Some z->pin z=x.
Proof. destruct x as[[[u|d]|p]|k];cbn[read];try discriminate.
 - destruct(RadixCompactHostBase.memory u)as[m|]eqn:E;try discriminate;intros H;injection H as <-;rewrite <-(@RadixCompactHostBase.mem_inv u m E);reflexivity.
 - destruct p as[[v|r|c]|c];try discriminate;intros H;now injection H as <-. Qed.
Lemma pin_pol x:RadixCompactHost.pos(pin x)=RadixCompactCommon.positive x.
Proof. destruct x as[m|r];[reflexivity|destruct r;reflexivity]. Qed.
Lemma pin_deg x:RadixCompactHost.aux(pin x)=RadixCompactCommon.arity x.
Proof. destruct x as[m|r];[reflexivity|destruct r;reflexivity]. Qed.

Section Installation.
Variable b:nat.
Definition label:=@RadixCompactCommon.label RadixCompactHost.label b.
Definition old:=@RadixCompactCommon.old RadixCompactHost.label b.
Definition front:=@RadixCompactCommon.front RadixCompactHost.label b read RadixCompactHost.pos.
Definition pos:=@RadixCompactCommon.pos RadixCompactHost.label b RadixCompactHost.pos.
Definition aux:=@RadixCompactCommon.aux RadixCompactHost.label b RadixCompactHost.aux.
Definition table:=@RadixCompactCommon.table RadixCompactHost.label b pin read RadixCompactHost.pos(RadixCompactHost.table b).
Lemma signature:rules_well_formed pos aux table(Nat.max(24+S b)(Nat.max(Nat.max(Nat.max(Nat.max 32(Nat.max(12+b)20))20)12)20)).
Proof. apply(@RadixCompactCommon.signature _ b pin read _ _ _ reflected known pin_pol pin_deg),RadixCompactHost.signature. Qed.
Lemma right_hit p n g:RadixCompactHost.table b p n=Some g->table(front p)(front n)=Some(place front g).
Proof. apply(@RadixCompactCommon.active _ b pin read _ _ _ known pin_pol _ (RadixCompactHost.signature b)). Qed.
Lemma right_pos x:pos(front x)=RadixCompactHost.pos x.
Proof. apply RadixPortUnion.installed_pol;apply(@RadixCompactCommon.same_pol _ b pin read _ known pin_pol). Qed.
Lemma right_aux x:aux(front x)=RadixCompactHost.aux x.
Proof. apply RadixPortUnion.installed_aux;apply(@RadixCompactCommon.same_aux _ b pin read _ _ known pin_deg). Qed.
Lemma shared x:RadixCompactCommon.positive x=true->front(pin x)=old(RadixCompactCommon.parent b x).
Proof. apply(@RadixCompactCommon.common _ b pin read _ reflected pin_pol). Qed.
Definition width s:=old(@RadixCompactRelease.Old b s).
Definition source h:=width(@RadixCompactWidth.left b(RadixBackendRelocate.hd h)).
Definition dest h:=old(RadixCompactCommon.parent b(RadixCompactCommon.Memory(RadixRAMTrie.hd h))).
Definition heads:=[NetWords.E;NetWords.B;Digit false;Digit true;L;C;F;KL;KR;KD].
Definition same_src(x:label)(h:NetWords.head):{x=source h}+{x<>source h}.
Proof. destruct h;try destruct b0;RadixPortFallback.decide_tag. Defined.
Definition head_at:=RadixPortFallback.find_tag heads source same_src.
Lemma src_ref h:head_at(source h)=Some h.
Proof. apply RadixPortFallback.reflect_tag;[intros [];try destruct b0;cbn;tauto|intros [] [];repeat match goal with z:bool|-_=>destruct z end;intro E;first[reflexivity|discriminate E]]. Qed.
Lemma src_inv x h:head_at x=Some h->source h=x.
Proof. apply RadixPortFallback.exact_tag. Qed.
Lemma src_pos h:pos(source h)=true. Proof. destruct h;try destruct b0;reflexivity. Qed.
Lemma src_aux h:aux(source h)=NetWords.arity h. Proof. destruct h;try destruct b0;reflexivity. Qed.
Lemma dst_pos h:pos(dest h)=true. Proof. destruct h;try destruct b0;reflexivity. Qed.
Lemma dst_aux h:aux(dest h)=NetWords.arity h. Proof. destruct h;try destruct b0;reflexivity. Qed.
End Installation.
Print Assumptions signature.
