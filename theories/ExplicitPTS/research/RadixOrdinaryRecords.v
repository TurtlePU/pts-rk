From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget CompactRecords Framing RecordCodec RAMLayout RAMPlacement.
From PTSrk.ExplicitPTS.research Require RadixBackendIndexed RadixBackendRelocate RadixSpanBank RadixCatalog RadixInternBank OccurrenceViews AdaptiveMarker RadixRAMBuild.
Import ListNotations.
Set Implicit Arguments.
Definition token t:=match t with rank n=>rank_token n|symbol n=>global_token n|index n=>index_token n|node op _ _=>binary_token op end.
Definition kind t:=match t with rank_token _=>rSort 0|global_token _=>rGlobal 0|index_token _=>rVar 0|binary_token prod_tag=>rPi|binary_token lam_tag=>rLam|binary_token app_tag=>rApp end.
Definition payload t:=match t with rank_token n|global_token n|index_token n=>n|binary_token _=>0 end.
Definition raw f t e:RadixBackendIndexed.entry:=(RadixBackendRelocate.tag_id(kind t),digits f(payload t),e).
Definition entry f(z:tree*nat):=raw f(token(fst z))(digits f(snd z+size(fst z))).
Definition bank f ts:=map(entry f)(RadixSpanBank.sites 0 ts).
Lemma width f ts:Forall(RadixBackendIndexed.uniform f)(bank f ts).
Proof. unfold bank;rewrite Forall_map;apply Forall_forall;intros[t j] _;split;apply digits_length. Qed.
Lemma tree_count t:nodes(raw_node t)=size t.
Proof. induction t;try reflexivity;destruct o;cbn [raw_node nodes size];lia. Qed.
Lemma head_bounds t:payload(token t)<=token_word(token t).
Proof. destruct t;try destruct o;cbn[payload token token_word];lia. Qed.
Lemma token_safe f t:Forall(fun z=>token_word z<2^f)(prefix t)->payload(token t)<2^f.
Proof. intro Fit;eapply Nat.le_lt_trans;[apply head_bounds|destruct t;apply(Forall_inv Fit)]. Qed.
Lemma decoded f t p:payload(token t)<2^f->p+size t<2^f->RadixBackendIndexed.decoded(entry f(t,p))=Cell(Some(top(raw_node t)))(p+size t).
Proof. intros Small End;unfold RadixBackendIndexed.decoded,entry,raw;cbn [fst snd];rewrite digits_number by exact End;f_equal;f_equal;destruct t.
 - change(rSort(number(digits f r))=rSort r);now rewrite digits_number.
 - change(rGlobal(number(digits f i))=rGlobal i);now rewrite digits_number.
 - change(rVar(number(digits f k))=rVar k);now rewrite digits_number.
 - destruct o;unfold RadixBackendRelocate.S.scope_tag;cbn [raw_node top token payload fst snd];rewrite digits_number by (apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia);reflexivity. Qed.
Lemma emit_tree f t:forall p tail,Forall(fun z=>token_word z<2^f)(prefix t)->p+size t<2^f->
 map RadixBackendIndexed.decoded(map(entry f)(OccurrenceViews.roots t p))++tail=emit p(raw_node t)tail.
Proof. induction t;intros p tail Safe End.
 1-3:cbn [OccurrenceViews.roots map List.app];rewrite decoded by(try exact End;apply token_safe,Safe);reflexivity.
 cbn [OccurrenceViews.roots map];rewrite !map_app.
 pose proof(Forall_inv_tail Safe)as Both;apply Forall_app in Both as[L R];
 rewrite decoded by(try exact End;apply token_safe,Safe);cbn[List.app];rewrite <-app_assoc;
 rewrite IHt2,IHt1 by(cbv beta;try assumption;cbn [size]in End;lia);rewrite <-!tree_count;destruct o;reflexivity. Qed.
Lemma raw_children xs t:forall i u k,placed xs i(raw_node t)->In(u,k)(OccurrenceViews.roots t i)->placed xs k(raw_node u).
Proof. induction t;intros i0 u k0 Here In0;cbn[OccurrenceViews.roots]in In0;destruct In0 as[E|E];try contradiction;try solve[now injection E as <- <-].
 apply in_app_or in E as[L|R];pose proof(children_placed _ _ _ Here)as Kids;cbn [raw_node children_of situated]in Kids;destruct Kids as[A[B _]];[eapply IHt1;eassumption|rewrite tree_count in B;eapply IHt2;eassumption]. Qed.
Lemma in_forest xs f ts:forall p,skipn p xs=map RadixBackendIndexed.decoded(map(entry f)(RadixSpanBank.sites p ts))->
 Forall(fun z=>token_word z<2^f)(RadixInternBank.source ts)->p+length(RadixInternBank.source ts)<2^f->
 forall t j,In(t,j)(RadixSpanBank.sites p ts)->placed xs j(raw_node t).
Proof. induction ts as[|a ts IH];intros p Skip Tokens Cap t j At;[contradiction|].
 change(Forall (fun z=>token_word z<2^f) (prefix a++RadixInternBank.source ts))in Tokens;apply Forall_app in Tokens as[A B];
 change(p+length(prefix a++RadixInternBank.source ts)<2^f)in Cap;rewrite length_app,prefix_length in Cap;
 change(In(t,j)(OccurrenceViews.roots a p++RadixSpanBank.sites(p+size a)ts))in At;
 change(skipn p xs=map RadixBackendIndexed.decoded(map(entry f)(OccurrenceViews.roots a p++RadixSpanBank.sites(p+size a)ts)))in Skip;
 rewrite !map_app,emit_tree in Skip by(try exact A;lia);
 apply in_app_or in At as[L|R];[eapply raw_children;[eexists;exact Skip|exact L]|];
 eapply (IH(p+size a));[pose proof(@skipped_emit (raw_node a)p xs _ Skip)as Ready;now rewrite tree_count in Ready|exact B|lia|exact R]. Qed.
Theorem placed_bank f ts t j:Forall(fun z=>token_word z<2^f)(RadixInternBank.source ts)->length(RadixInternBank.source ts)<2^f->
 In(t,j)(RadixSpanBank.sites 0 ts)->placed(map RadixBackendIndexed.decoded(bank f ts))j(raw_node t).
Proof. intros S F At;exact(@in_forest (map RadixBackendIndexed.decoded(bank f ts))f ts 0 eq_refl S F t j At). Qed.
Lemma lift_rename v:forall j k,AdaptiveMarker.embed(lift j k v)=lift j k(AdaptiveMarker.embed v).
Proof. induction v;intros;cbn [AdaptiveMarker.embed lift];congruence. Qed.
Lemma sub_rename body:forall k arg,AdaptiveMarker.embed(substitute k arg body)=substitute k(AdaptiveMarker.embed arg)(AdaptiveMarker.embed body).
Proof. induction body;intros j arg;cbn [AdaptiveMarker.embed substitute];try reflexivity;[destruct(k?=j);try reflexivity;apply lift_rename|now rewrite IHbody1,IHbody2]. Qed.
Print Assumptions placed_bank.
