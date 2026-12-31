From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetExchange NetControl NetNativeRules NetNativeReturns.
Import ListNotations.
(** Waiting states with the same operation have the same symbol. The
    data roots stored by that operation occupy ordinary auxiliary ports. *)
Inductive continuation:=
 |KBuild (frame:unary)
 |KStartMerge (dir:bool)
 |KMergeChildren (dir:bool)
 |KInitialValue
 |KAfterPropagation
 |KDivide
 |KRestore
 |KRejoin
 |KKeep
 |KOrdered
 |KBankCopies
 |KMarked
 |KPropagated
 |KSortReplies
 |KStartGather
 |KTagChildren (request:bool)
 |KStoreValue
 |KStripKeys
 |KMulCopies
 |KMulNext
 |KAddFlag (q:bool)
 |KContinueTest (x:bool)
 |KCanonical
 |KStripZeros
 |KBroadcastBoth
 |KFetched
 |KUnwrapBoth
 |KEnumerateBoth
 |KAddCounts .
Definition label (k:post):continuation:=match k with
 |Build frame=>KBuild frame
 |StartMerge dir=>KStartMerge dir
 |MergeChildren dir=>KMergeChildren dir
 |InitialValue=>KInitialValue
 |AfterPropagation=>KAfterPropagation
 |Divide _ _=>KDivide
 |Restore _=>KRestore
 |Rejoin _=>KRejoin
 |Keep _=>KKeep
 |Ordered=>KOrdered
 |BankCopies=>KBankCopies
 |Marked _=>KMarked
 |Propagated _=>KPropagated
 |SortReplies=>KSortReplies
 |StartGather=>KStartGather
 |TagChildren request _ _=>KTagChildren request
 |StoreValue _=>KStoreValue
 |StripKeys=>KStripKeys
 |MulCopies _ _=>KMulCopies
 |MulNext _ _=>KMulNext
 |AddFlag q=>KAddFlag q
 |ContinueTest x _=>KContinueTest x
 |Canonical=>KCanonical
 |StripZeros=>KStripZeros
 |BroadcastBoth _ _=>KBroadcastBoth
 |Fetched _=>KFetched
 |UnwrapBoth _ _=>KUnwrapBoth
 |EnumerateBoth _ _=>KEnumerateBoth
 |AddCounts=>KAddCounts
 end.
Definition cells (k:continuation):nat:=match k with
 |KBuild frame=>0
 |KStartMerge dir=>0
 |KMergeChildren dir=>0
 |KInitialValue=>0
 |KAfterPropagation=>0
 |KDivide=>2
 |KRestore=>1
 |KRejoin=>1
 |KKeep=>1
 |KOrdered=>0
 |KBankCopies=>0
 |KMarked=>1
 |KPropagated=>1
 |KSortReplies=>0
 |KStartGather=>0
 |KTagChildren request=>2
 |KStoreValue=>1
 |KStripKeys=>0
 |KMulCopies=>2
 |KMulNext=>2
 |KAddFlag q=>0
 |KContinueTest x=>1
 |KCanonical=>0
 |KStripZeros=>0
 |KBroadcastBoth=>2
 |KFetched=>1
 |KUnwrapBoth=>2
 |KEnumerateBoth=>2
 |KAddCounts=>0
 end.
Definition frame (k:continuation)(ts:list tree):post:=match k with
 |KBuild frame=>Build frame
 |KStartMerge dir=>StartMerge dir
 |KMergeChildren dir=>MergeChildren dir
 |KInitialValue=>InitialValue
 |KAfterPropagation=>AfterPropagation
 |KDivide=>Divide (nth 0 ts Nil) (nth 1 ts Nil)
 |KRestore=>Restore (nth 0 ts Nil)
 |KRejoin=>Rejoin (nth 0 ts Nil)
 |KKeep=>Keep (nth 0 ts Nil)
 |KOrdered=>Ordered
 |KBankCopies=>BankCopies
 |KMarked=>Marked (nth 0 ts Nil)
 |KPropagated=>Propagated (nth 0 ts Nil)
 |KSortReplies=>SortReplies
 |KStartGather=>StartGather
 |KTagChildren request=>TagChildren request (nth 0 ts Nil) (nth 1 ts Nil)
 |KStoreValue=>StoreValue (nth 0 ts Nil)
 |KStripKeys=>StripKeys
 |KMulCopies=>MulCopies (nth 0 ts Nil) (nth 1 ts Nil)
 |KMulNext=>MulNext (nth 0 ts Nil) (nth 1 ts Nil)
 |KAddFlag q=>AddFlag q
 |KContinueTest x=>ContinueTest x (nth 0 ts Nil)
 |KCanonical=>Canonical
 |KStripZeros=>StripZeros
 |KBroadcastBoth=>BroadcastBoth (nth 0 ts Nil) (nth 1 ts Nil)
 |KFetched=>Fetched (nth 0 ts Nil)
 |KUnwrapBoth=>UnwrapBoth (nth 0 ts Nil) (nth 1 ts Nil)
 |KEnumerateBoth=>EnumerateBoth (nth 0 ts Nil) (nth 1 ts Nil)
 |KAddCounts=>AddCounts
 end.
Lemma frame_fields k:frame(label k)(post_slots k)=k. Proof. now destruct k. Qed.
Lemma count_fields k:length(post_slots k)=cells(label k). Proof. now destruct k. Qed.
Lemma frame_id k ts:label(frame k ts)=k. Proof. now destruct k. Qed.
Lemma skeleton_id k:skeleton k=frame(label k)(links 0(cells(label k))). Proof. now destruct k. Qed.
Lemma same_id k:label(skeleton k)=label k. Proof. now destruct k. Qed.
Definition frame_tags:=map label posts.
Lemma frame_complete k:In k frame_tags.
Proof. pose proof(post_member(frame k []))as H;unfold frame_tags;pose proof(in_map label _ _ H)as T;rewrite same_id,frame_id in T;exact T. Qed.
Inductive count:=zero|one|two.
Definition cells_of n:=match n with zero=>0|one=>1|two=>2 end.
Definition count_of n:=match n with 0=>zero|1=>one|_=>two end.
Lemma count_exact n:n<=2->cells_of(count_of n)=n. Proof. destruct n as [|[|[|n]]];cbn;lia. Qed.
Inductive symbol:=Data(h:head)|Reply(n:count)|Job(c:control)|Post(k:continuation)|JoinLeft(k:binary)|JoinRight(k:binary)(n:count).
Definition aux s:=match s with Data h=>arity h|Reply n=>cells_of n|Job c=>S(registers c)|Post k=>S(cells k)|JoinLeft _=>2|JoinRight _ n=>S(cells_of n)end.
Definition counts:=[zero;one;two].
Definition names:=map Data heads++map Reply counts++map Job controls++map Post frame_tags++map JoinLeft joins++flat_map(fun b=>map(JoinRight b)counts)joins.
Lemma all_counts n:In n counts. Proof. destruct n;cbn;tauto. Qed.
Lemma finite s:In s names.
Proof. destruct s;unfold names;repeat rewrite in_app_iff.
 - left;apply in_map,all_heads.
 - right;left;apply in_map,all_counts.
 - right;right;left;apply in_map,in_controls.
 - right;right;right;left;apply in_map,frame_complete.
 - right;right;right;right;left;apply in_map,join_member.
 - right;right;right;right;right;apply in_flat_map;exists k;split;[apply join_member|apply in_map,all_counts]. Qed.
