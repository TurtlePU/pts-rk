From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames
  RadixLookup RadixScatterNextInputs RadixReplyRows RadixReplyValues RadixGatherPorts RadixScatterNextResolve
  RadixScatterNextAffine RadixScatterNextAffinePorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Fixpoint fields f p e cap l h s:list column:=match f with 0=>[]|S k=>
 (Fixed(Nat.odd p)(Nat.odd e)(Nat.odd cap),Stored(Nat.odd l)(Nat.odd h)(Nat.odd s))::
 fields k(Nat.div2 p)(Nat.div2 e)(Nat.div2 cap)(Nat.div2 l)(Nat.div2 h)(Nat.div2 s)end.
Lemma projections f :forall p e c l h s,
 let xs:=fields f p e c l h s in stat position xs=digits f p /\ stat limit xs=digits f e /\
 stat ceiling xs=digits f c /\ RadixScatterNextAffine.donor lo xs=digits f l /\
 RadixScatterNextAffine.donor hi xs=digits f h /\ RadixScatterNextAffine.donor src xs=digits f s /\ length xs=f.
Proof. induction f;intros p e c l h s;[cbn;auto 8|].
 destruct(IHf(Nat.div2 p)(Nat.div2 e)(Nat.div2 c)(Nat.div2 l)(Nat.div2 h)(Nat.div2 s))as(A&B&C&D&E&F&G).
 cbn [fields stat RadixScatterNextAffine.donor digits map fst snd position limit ceiling lo hi src length] in *;
 unfold stat,RadixScatterNextAffine.donor in *;cbn [map fst snd position limit ceiling lo hi src];now rewrite A,B,C,D,E,F,G.
Qed.
Lemma static_columns f :forall p e c l h s,
 map fst(fields f p e c l h s)=map fst(fields f p e c 0 0 0).
Proof. induction f;intros;cbn [fields map fst];[reflexivity|f_equal;apply IHf]. Qed.
Lemma donor_columns f :forall p e c l h s,
 interleave(fields f p e c l h s)=interleave(fields f 0 0 0 l h s).
Proof. induction f;intros;cbn [fields interleave flat_map snd lo hi src List.app];[reflexivity|now rewrite IHf]. Qed.
Lemma interleave_width f :forall p e c l h s,length(interleave(fields f p e c l h s))=3*f.
Proof. induction f;intros;cbn [fields interleave flat_map List.app length];[reflexivity|rewrite IHf;lia]. Qed.
Lemma all_zero f:interleave(fields f 0 0 0 0 0 0)=repeat false (3*f).
Proof. induction f;[reflexivity|change(false::false::false::interleave(fields f 0 0 0 0 0 0)=repeat false (3*S f));rewrite IHf;replace(3*S f)with(S(S(S(3*f))))by lia;reflexivity]. Qed.
Lemma reverse_high bs p :forall use clip sums acc,
 evaluate_out(high_code bs p)use clip sums acc=
 evaluate_out p use clip sums (rev(map(fun b=>negb use && b)bs)++acc).
Proof. induction bs;intros;[reflexivity|cbn [high_code evaluate_out map rev];rewrite IHbs,<-app_assoc;reflexivity]. Qed.
Lemma reverse_low caps :forall backs sums tag use clip acc,length caps=length backs->length caps=length sums->
 evaluate_out(low_code(combine caps backs)tag)use clip sums acc=
 (if use then false else tag)::(rev(if use then if clip then caps else sums else backs)++acc).
Proof. induction caps;intros [|b backs][|s sums] tag use clip acc H J;try discriminate;[destruct use,clip;reflexivity|].
 cbn [combine low_code evaluate_out List.tl hd];rewrite IHcaps by (cbn [length]in *;lia).
 destruct use,clip;cbn [rev choose];rewrite <-app_assoc;reflexivity. Qed.
Definition fallback f cap id block:=script(rev(digits f block))(combine(rev(digits f cap))(rev(digits f id)))true.
Definition component f p e cap id block ok l h s:=Row ok(fields f p e cap l h s)(fallback f cap id block).
Lemma component_fit f p e c id block ok l h s:fits f (component f p e c id block ok l h s).
Proof. split;[apply (projections f p e c l h s)|]. do 3 eexists;split;[reflexivity|];rewrite length_combine,!length_rev,!digits_length,Nat.min_id;auto. Qed.
Lemma zero_digits f :digits f 0=repeat false f. Proof. induction f;[reflexivity|cbn[digits Nat.div2 Nat.odd];now rewrite IHf]. Qed.
Lemma masked use bs:map(fun b=>negb use && b)bs=if use then repeat false(length bs)else bs.
Proof. destruct use;induction bs;cbn;auto;f_equal;assumption. Qed.
Lemma digits_canon f bs :length bs=f->digits f(number bs)=bs.
Proof. intro L;apply binary_injective;[rewrite digits_length;lia|rewrite digits_number;[reflexivity|rewrite <-L;apply word_range]]. Qed.
Theorem encoded_address f p e c id block ok l h s:c<2^f->
 value(component f p e c id block ok l h s)=RadixLevelGather.bits f
 (match RadixScatterNextAffine.address ok (fields f p e c l h s)with Some a=>Original a|None=>Window id block end).
Proof.
 intro C;set(cs:=fields f p e c l h s).
 destruct(projections f p e c l h s)as(P&E&Cap&L&H&S&N);fold cs in P,E,Cap,L,H,S,N.
 unfold component,value,evaluate,fallback,script;cbn [valid columns ending];fold cs;unfold RadixScatterNextAffine.address.
 pose proof(advance_width cs zero)as Len;destruct(advance cs zero)as [g bs];cbn [snd]in Len;rewrite N in Len.
 rewrite app_nil_r,reverse_high,app_nil_r,masked,length_rev,digits_length.
 rewrite reverse_low by(now rewrite !length_rev,?digits_length,?Len).
 unfold num_static;rewrite Cap,digits_number by assumption.
 destruct(usable ok g), (clipped g);cbn [RadixLevelGather.bits];rewrite ?rev_involutive,?rev_repeat,?digits_canon,?zero_digits by assumption;reflexivity.
Qed.

Definition triple f (bs:bytes):=Segment (scalar_of f bs)(scalar_of f(skipn f bs))
  (scalar_of f(skipn f(skipn f bs))).
Definition woven f (x:bytes):=let d:=triple f(tag_field f x)in
 interleave(fields f 0 0 0(lower d)(upper d)(source d)).
Definition selector f (xs:list bytes)(q:bytes):=predecessor f xs(RadixLookup.address f q).
Definition wire_reply f xs q:=RadixGatherPorts.response f(3*f)(fun _=>[])(woven f)xs q.
Definition active f p e c id block (v:option bytes):=
 let d:=match v with None=>Segment 0 0 0|Some x=>triple f(tag_field f x)end in
 component f p e c id block (match v with Some _=>true|None=>false end)(lower d)(upper d)(source d).
Lemma reply_wire f p e c id block xs q:
 payload(active f p e c id block(selector f xs q))=wire_reply f xs q.
Proof. unfold selector,wire_reply,RadixGatherPorts.response;destruct(predecessor f xs(RadixLookup.address f q))as [x|].
 - change(true::interleave(fields f p e c (lower(triple f(tag_field f x)))(upper(triple f(tag_field f x)))(source(triple f(tag_field f x))))=true::woven f x).
   now rewrite donor_columns.
 - change(false::interleave(fields f p e c 0 0 0)=false::repeat false(3*f));now rewrite donor_columns,all_zero.
Qed.
Lemma static_program f p e c id block src:
 program(columns(active f p e c id block src))(ending(active f p e c id block src))=
 program(columns(active f p e c id block None))(ending(active f p e c id block None)).
Proof. destruct src;[unfold program;cbn [active component columns ending];now rewrite static_columns|reflexivity]. Qed.
Lemma triple_contents f cap x:lower x<2^f->upper x<2^f->cap<2^f->
 triple f(contents f cap x)=Segment(lower x)(upper x)(Nat.min(source x)cap).
Proof. intros L U C;unfold triple,contents.
 destruct(@field_fit f (lower x) (digits f (upper x)++digits f(Nat.min(source x)cap)) L)as [A B];rewrite A,B.
 destruct(@field_fit f (upper x) (digits f(Nat.min(source x)cap)) U)as [D E];rewrite D,E.
 assert(F:Nat.min(source x)cap<2^f)by(pose proof(Nat.le_min_r (source x)cap);lia).
 rewrite <-(app_nil_r(digits f(Nat.min(source x)cap)));rewrite(proj1(@field_fit f _ [] F));reflexivity.
Qed.
Lemma in_range f p e c l h s ok:p<2^f->e<2^f->c<2^f->l<2^f->h<2^f->s<2^f->
 RadixScatterNextAffine.address ok (fields f p e c l h s)=
 if ok && (l<=?p) && (e<=?h)then Some(Nat.min(s+(p-l))c)else None.
Proof. intros;rewrite address_value;unfold num_static,num_donor;
 destruct(projections f p e c l h s)as(P&E&C&L&H'&S&N);now rewrite P,E,C,L,H',S,!digits_number by assumption.
Qed.
Theorem resolve_value f n c v ps i id block w:
 RadixScatterNextResolve.valid f c v ->block*w+w<2^f->0<w->
 let p:=block*w in let selected:=selector f(rows f n c v ps)(RadixScatterNextResolve.query f n i p)in
 value(active f p(p+w)c id block selected)=RadixLevelGather.bits f
 (match alias v 0 p w with Some a=>Original(Nat.min a c)|None=>Window id block end).
Proof.
 intros [Ext Cap] End W p selected;assert(Pos:p<2^f)by(unfold p;lia).
 set(xs:=rows f n c v ps);set(q:=RadixScatterNextResolve.query f n i p);fold xs q in selected.
 assert(Orig:reported f c p w (RadixScatterNextResolve.reply f xs q)=
 option_map(fun a=>Nat.min a c)(alias v 0 p w)).
 { apply resolve_reply;[split;assumption|assumption|assumption]. }
 destruct(@group_predecessor_total f f xs q)as [_ Pick];rewrite no_check in Pick.
 unfold RadixScatterNextResolve.reply,RadixGatherPorts.response in Orig;subst selected;unfold selector.
 destruct(predecessor f xs(RadixLookup.address f q))as [x|]eqn:R.
 - destruct(Pick x eq_refl)as [X [[As [LE _]] _]].
   destruct(@only_write f n c v ps x X As)as [d [D ->]].
   pose proof(limits _ _ _ D)as [Bound Strict];assert(L:lower d<2^f)by lia;assert(U:upper d<2^f)by lia.
   destruct(@entered_write f c d L)as [Ad Field];unfold q in LE;rewrite Ad,(proj1(@entered_query f n i p Pos))in LE.
   change(reported f c p w(true::tag_field f(RadixScatterNextResolve.write f c d))=option_map(fun a=>Nat.min a c)(alias v 0 p w))in Orig.
   rewrite Field,reported_fields in Orig by assumption.
   change (value(component f p(p+w)c id block true (lower(triple f(tag_field f(RadixScatterNextResolve.write f c d))))
       (upper(triple f(tag_field f(RadixScatterNextResolve.write f c d)))) (source(triple f(tag_field f(RadixScatterNextResolve.write f c d)))))=RadixLevelGather.bits f(match alias v 0 p w with Some a=>Original(Nat.min a c)|None=>Window id block end)).
   rewrite Field,triple_contents,encoded_address by assumption;cbn [lower upper source].
   rewrite in_range by(first [assumption|unfold p;assumption|pose proof(Nat.le_min_r (source d)c);lia]).
   rewrite(proj2(Nat.leb_le _ _) LE);cbn [andb];rewrite saturated.
   unfold maps_at in Orig;rewrite Orig;destruct(alias v 0 p w);reflexivity.
 - change(None=option_map(fun a=>Nat.min a c)(alias v 0 p w))in Orig.
   change(value(component f p(p+w)c id block false 0 0 0)=RadixLevelGather.bits f(match alias v 0 p w with Some a=>Original(Nat.min a c)|None=>Window id block end)).
   rewrite encoded_address by assumption;rewrite address_value;cbn [andb]. destruct(alias v 0 p w);[discriminate|reflexivity].
Qed.
Print Assumptions resolve_value.

Definition piece_row f n c id w v ps i b:=active f(b*w)(b*w+w)c id b
 (selector f(rows f n c v ps)(RadixScatterNextResolve.query f n i(b*w))).
Lemma piece_fit f n c id w v ps i b:fits f(piece_row f n c id w v ps i b).
Proof. unfold piece_row,active;apply component_fit. Qed.
Lemma piece_program f n c id w v ps i b:
 program(columns(piece_row f n c id w v ps i b))(ending(piece_row f n c id w v ps i b))=
 program(columns(active f(b*w)(b*w+w)c id b None))(fallback f c id b).
Proof. apply static_program. Qed.
Lemma woven_sizes f n c v ps:Forall (size_ok 0(3*f)(fun _=>[])(woven f))(rows f n c v ps).
Proof. apply Forall_forall;intros x _;split;[reflexivity|intros _;unfold woven;apply interleave_width]. Qed.
Print Assumptions reply_wire.
Print Assumptions piece_program.
