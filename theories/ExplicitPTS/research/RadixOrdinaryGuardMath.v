From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryRecords RadixAddressed AdaptiveMarker.
Set Implicit Arguments.
Lemma size_lift x:forall k d,size(lift k d x)=size x.
Proof. induction x;intros;cbn [size lift];congruence. Qed.
Lemma positive x:0<size x.
Proof. destruct x;cbn[size];lia. Qed.
Lemma body_lower body:forall k v,size body<=size(substitute k v body).
Proof. induction body;intros j v;cbn[substitute size];try lia;[destruct(k?=j);cbn[size];try lia;rewrite size_lift;apply positive|specialize(IHbody1 j v);specialize(IHbody2(under o j)v);lia]. Qed.
Lemma hit_lower body:forall k v i,first k body=Some i->size v<=size(substitute k v body).
Proof. induction body;intros j v i0 H;cbn[first]in H;try discriminate.
 - destruct(k=?j)eqn:Eq;try discriminate;apply Nat.eqb_eq in Eq;subst j;cbn[substitute];rewrite Nat.compare_refl,size_lift;lia.
 - destruct(first j body1)as[p|]eqn:L;cbn[substitute size];[specialize(IHbody1 _ v _ L);lia|].
   destruct(first(under o j)body2)as[p|]eqn:R;try discriminate;specialize(IHbody2 _ v _ R);lia. Qed.
Lemma sentinel body:forall k,substitute k AdaptiveMarker.marker(AdaptiveMarker.embed body)=AdaptiveMarker.mark k body.
Proof. induction body;intro j;cbn[AdaptiveMarker.embed AdaptiveMarker.mark substitute];try reflexivity;now rewrite IHbody1,IHbody2. Qed.
Definition choose_argument v t:=if size v<=?size t then AdaptiveMarker.embed v else AdaptiveMarker.marker.
Theorem bounded_substitution body value target k:
 (substitute k(choose_argument value target)(AdaptiveMarker.embed body)=AdaptiveMarker.embed target <-> substitute k value body=target) /\
 size(choose_argument value target)<=size target.
Proof. unfold choose_argument;destruct(Nat.leb_spec0(size value)(size target))as[Small|Large].
 - rewrite <-RadixOrdinaryRecords.sub_rename,!AdaptiveMarker.size_embed;split;[split;[intro E;apply(f_equal(AdaptiveMarker.fill value))in E;now rewrite !AdaptiveMarker.fill_embed in E|now intros ->]|exact Small].
 - split;[|apply positive]. destruct(first k body)as[p|]eqn:F.
   + assert(H:size target<size(substitute k value body))by(pose proof(@hit_lower body k value p F);lia);split;[|intro E;rewrite E in H;lia].
     rewrite sentinel;intro E;apply(f_equal RadixAddressed.contains_marker)in E;rewrite RadixAddressed.marked_presence,F,RadixAddressed.embedded_marker_absent in E;discriminate.
   + assert(Free:first k(AdaptiveMarker.embed body)=None).
     { clear -F;revert k F;induction body;intros j F;cbn [first AdaptiveMarker.embed]in *;try assumption;try reflexivity.
       destruct(first j body1)eqn:L;try discriminate;rewrite IHbody1 by exact L;destruct(first(under o j)body2)eqn:R;try discriminate;now rewrite IHbody2 by exact R. }
     rewrite (@absent_independent (AdaptiveMarker.embed body) k AdaptiveMarker.marker(AdaptiveMarker.embed value)Free),<-RadixOrdinaryRecords.sub_rename.
     split;[intro E;apply(f_equal(AdaptiveMarker.fill value))in E;now rewrite !AdaptiveMarker.fill_embed in E|now intros ->]. Qed.
Print Assumptions bounded_substitution.
