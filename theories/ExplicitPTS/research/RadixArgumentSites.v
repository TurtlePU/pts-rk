From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactScope CompactMachine CompactRecords RecordRequests Intervals.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout RadixJointBounds RadixJointInput RadixDepthForest RadixAddressed RadixInternBank OccurrenceViews.
Import ListNotations.
Set Implicit Arguments.
Module L:=RadixArgumentLayout. Module I:=RadixInternBank. Module D:=RadixDepthForest. Module R:=RadixAddressed.
Definition window {A}(i n:nat)(xs:list(nat*A)):=NoDup(map (@fst _ _)xs) /\forall p,In p(map(@fst _ _)xs)->i<=p<i+n.
Lemma none {A} i n:window i n(@nil(nat*A)).
Proof. split;[constructor|cbn;tauto]. Qed.
Lemma join {A} i n j m k h(xs ys:list(nat*A)):window i n xs->window j m ys->i+n<=j->k<=i->j+m<=k+h->window k h(xs++ys).
Proof. intros [N X][M Y]Gap LB UB;unfold window;rewrite map_app;split.
 - apply NoDup_app;auto;intros p a b;specialize(X p a);specialize(Y p b);lia.
 - intros p In0;apply in_app_or in In0 as[a|b];[specialize(X p a)|specialize(Y p b)];lia.
Qed.
Lemma widen {A} i n j m(xs:list(nat*A)):window i n xs->j<=i->i+n<=j+m->window j m xs.
Proof. intros [N F] L R;split;auto;intros p H;specialize(F p H);lia. Qed.
Lemma parent {A} i n x l:window (S i)n l->window i(S n)((i,x)::l:list(nat*A)).
Proof. intros [N B];unfold window;cbn [map fst];split.
 - constructor;auto;intro T;specialize(B i T);lia.
 - intros p [->|In0];[lia|specialize(B p In0);lia].
Qed.
Lemma proof_unique c:forall i,window i(L.proof_size c)(L.labels c i).
Proof. induction c;intro i;try destruct name;cbn [L.labels];unfold L.proof_size at 1;cbn [CompactRecords.proof_node CompactRecords.nodes];apply parent.
 all:try apply none.
 all:try solve[eapply widen;[apply IHc|lia|unfold L.proof_size;lia]].
 all:eapply join;[apply IHc1|apply IHc2| | |];unfold L.proof_right,L.proof_left,L.proof_size,L.raw_size;lia.
Qed.
Lemma file_unique f:forall i,window i(L.lib_size f)(L.records f i).
Proof. induction f;intro i;[apply none|];cbn [L.records].
 destruct(proof_unique proof(S i+L.lib_size f))as[N1 W1];destruct(IHf(S i))as[N2 W2].
 unfold window;rewrite map_app;split.
 - apply NoDup_app;auto;intros p A B;specialize(W1 p A);specialize(W2 p B);lia.
 - intros p P;apply in_app_or in P as[A|B];[specialize(W1 p A)|specialize(W2 p B)];
 unfold L.lib_size,L.proof_size in *;cbn [CompactRecords.library_node CompactRecords.nodes];lia.
Qed.
Fixpoint owners e:=match e with L.Leaf _=>0|L.Fork _ l r=>owners l+owners r|L.Owner _ u=>S(owners u)end.
Definition count:=fold_right(fun e n=>owners e+n)0.
Lemma locate_count e:forall i,length(L.locate e i)=owners e.
Proof. induction e;intro i;cbn [L.locate owners length];rewrite ?length_app,?IHe,?IHe1,?IHe2;reflexivity. Qed.
Lemma directory_count rs:forall i,length(L.directory rs i)=count rs.
Proof. induction rs;intro i;[reflexivity|cbn [L.directory length];rewrite length_app,locate_count,IHrs;reflexivity]. Qed.
Lemma code_count c:forall p a,owners(L.main c p)+count(L.side c p a)=length(L.labels c p)+count a.
Proof. induction c;intros p a0;cbn [L.main L.side L.labels owners length];rewrite ?length_app.
 all:repeat match goal with IH:forall p a,owners(L.main ?c p)+count(L.side ?c p a)=_ |-context[L.side ?c ?j ?a]=>specialize(IH j a)end.
 all:unfold count in *;cbn [fold_right];lia.
Qed.
Lemma file_count f:forall i a,count(L.roots f i a)=length(L.records f i)+count a.
Proof. induction f;intros i a;[reflexivity|];cbn [L.roots L.records];rewrite length_app;
 change(owners(L.main proof(S i+L.lib_size f))+count(L.side proof(S i+L.lib_size f)(L.roots f(S i)a))= (length(L.labels proof(S i+L.lib_size f))+length(L.records f(S i)))+count a);
 rewrite code_count,IHf;lia. Qed.
Lemma same_sites f:Permutation(map(@fst _ _)(L.records f 0))(map(@fst _ _)(RadixJointInput.positions f)).
Proof. unfold RadixJointInput.positions,RadixJointInput.args;rewrite map_rev;apply Permutation_trans with(map(@fst _ _)(L.directory(L.roots f 0 [])0));[|apply Permutation_rev].
 apply NoDup_Permutation_bis.
 - apply (proj1(file_unique f 0)).
 - rewrite !length_map,directory_count,file_count;cbn [count fold_right];lia.
 - intros p In0;apply in_map_iff in In0 as[[q t][<- At]];cbn[fst];destruct(L.shared_interval(@L.in_file f 0 q t [] At)0)as[a[b[_ H]]];apply in_map_iff;exists(q,length a);auto.
Qed.
Lemma unique_source f:NoDup(map(@fst _ _)(RadixJointInput.positions f)).
Proof. eapply Permutation_NoDup;[apply same_sites|apply(proj1(file_unique f 0))]. Qed.
Lemma function_rows {A} rs:NoDup(map(@fst nat A)rs)->forall p x y,In(p,x)rs->In(p,y)rs->x=y.
Proof. induction rs as[|[s v]rs IH];intros N p x y A0 B;[contradiction|];inversion N as[|? ? Fresh ND];subst;
 destruct A0 as[U|U],B as[V|V];[congruence|injection U as -> ->|injection V as -> ->|eapply IH;eassumption].
 all:exfalso;apply Fresh;first[exact(in_map (@fst nat A)rs(p,y)V)|exact(in_map (@fst nat A)rs(p,x)U)].
Qed.
Lemma nroot t:length(I.roots t)=ClosedTarget.size t.
Proof. unfold I.roots;rewrite length_map,OccurrenceViews.roots_count;reflexivity. Qed.
Lemma owned_root p u e:L.owns p u e->forall i,exists k,In(p,i+k)(L.locate e i)/\nth_error(I.roots(L.term e))k=Some(L.term u).
Proof. induction 1;intro i.
 - subst;exists 0;cbn [L.locate];rewrite Nat.add_0_r;split;[left;reflexivity|cbn[L.term];destruct(L.term x);reflexivity].
 - destruct(IHowns i)as[k[At Root]];exists k;split;[right;exact At|exact Root].
 - destruct(IHowns(S i))as[k[At Root]];exists(S k);cbn [L.locate L.term];rewrite I.roots_node;split.
   + apply in_or_app;left;replace(i+S k)with(S i+k)by lia;assumption.
   + cbn [nth_error];rewrite nth_error_app1;auto;apply nth_error_Some;congruence.
 - destruct(IHowns(S i+ClosedTarget.size(L.term l)))as[k[At Root]];exists(S(ClosedTarget.size(L.term l)+k));cbn [L.locate L.term];rewrite I.roots_node;split.
   + apply in_or_app;right;replace(i+S(ClosedTarget.size(L.term l)+k))with(S i+ClosedTarget.size(L.term l)+k)by lia;assumption.
   + cbn [nth_error];rewrite nth_error_app2,nroot by(rewrite nroot;lia);replace(ClosedTarget.size(L.term l)+k-ClosedTarget.size(L.term l))with k by lia;exact Root.
Qed.
Lemma owned_forest p u rs:L.present p u rs->forall i,exists k,In(p,i+k)(L.directory rs i)/\nth_error(flat_map(fun e=>I.roots(L.term e))rs)k=Some(L.term u).
Proof. intros[e[Here Owner]];induction rs as[|x rs IH];intro i;[contradiction|];destruct Here as[<-|Here].
 - destruct(owned_root Owner i)as[k[At Root]];exists k;cbn [L.directory flat_map];split;[apply in_or_app;left;exact At|rewrite nth_error_app1;auto;apply nth_error_Some;congruence].
 - destruct(IH Here(i+ClosedTarget.size(L.term x)))as[k[At Root]];exists(ClosedTarget.size(L.term x)+k);cbn [L.directory flat_map];split.
   + apply in_or_app;right;rewrite Nat.add_assoc;exact At.
   + rewrite nth_error_app2,nroot by(rewrite nroot;lia);replace(ClosedTarget.size(L.term x)+k-ClosedTarget.size(L.term x))with k by lia;exact Root.
Qed.
Lemma linked f p c:scoped_file f=true->In(p,c)(L.records f 0)->exists k,In(p,k)(RadixJointInput.positions f)/\
 nth_error(flat_map I.roots(RadixJointBounds.forest f))k=Some(AdaptiveMarker.embed(RecordRequests.erase c)).
Proof. intros Sc H;destruct(owned_forest(@L.in_file f 0 p c [] H)0)as[k[At Root]];exists k;split;[unfold RadixJointInput.positions;rewrite <-in_rev;exact At|].
 unfold RadixJointBounds.forest;rewrite flat_map_app;unfold RadixJointInput.args.
 assert(E:forall xs,flat_map I.roots(map L.term xs)=flat_map(fun e=>I.roots(L.term e))xs).
 { induction xs;[reflexivity|cbn[map flat_map];now rewrite IHxs]. } rewrite E.
 rewrite nth_error_app1;[rewrite Root;f_equal;apply L.erased;apply(@L.indexed_file f(L.file_legal f Sc)0 p c H)|apply nth_error_Some;congruence].
Qed.
Definition flag t:=(R.required_depth t=?0).
Lemma rooted t:D.bits t=map flag(I.roots t).
Proof. induction t;try reflexivity;cbn [D.bits];rewrite I.roots_node;cbn [map];rewrite map_app,IHt1,IHt2;reflexivity. Qed.
Lemma flags_forest ts:D.bank ts=map flag(flat_map I.roots ts).
Proof. induction ts;[reflexivity|cbn[D.bank flat_map];rewrite map_app,<-rooted,<-IHts;reflexivity]. Qed.
Lemma embedded_depth t:R.required_depth(AdaptiveMarker.embed t)=R.required_depth t.
Proof. induction t;cbn[AdaptiveMarker.embed R.required_depth];congruence. Qed.
Theorem argument_flag f p c:scoped_file f=true->In(p,c)(L.records f 0)->exists k,In(p,k)(RadixJointInput.positions f)/\
 (forall j,In(p,j)(RadixJointInput.positions f)->j=k)/\nth_error(D.bank(RadixJointBounds.forest f))k=Some(flag(RecordRequests.erase c)) /\
 (flag(RecordRequests.erase c)=true <->closed 0(RecordRequests.erase c)).
Proof. intros Sc H;destruct(@linked f p c Sc H)as[k[At Site]];exists k;split;[exact At|];split;[intros j Here;eapply function_rows;[exact(unique_source f)|exact Here|exact At]|];split.
 - rewrite flags_forest,nth_error_map,Site;cbn[option_map];unfold flag;now rewrite embedded_depth.
 - unfold flag;rewrite Nat.eqb_eq,<-R.required_exact;lia.
Qed.
Print Assumptions argument_flag.
Print Assumptions unique_source.
Lemma positive e:0<ClosedTarget.size(L.term e). Proof. destruct(L.term e);cbn;lia. Qed.
Lemma locate_range e:forall i p k,In(p,k)(L.locate e i)->i<=k<i+ClosedTarget.size(L.term e).
Proof. induction e;intros i p k H;cbn[L.locate]in H;[contradiction|apply in_app_or in H as[A|B]|destruct H as[E|Rest]].
 - specialize(IHe1 _ _ _ A);cbn[L.term ClosedTarget.size];lia.
 - specialize(IHe2 _ _ _ B);cbn[L.term ClosedTarget.size];lia.
 - injection E as <- <-;pose proof(positive e);cbn[L.term];lia.
 - exact(IHe _ _ _ Rest).
Qed.
Lemma directory_range rs:forall i p k,In(p,k)(L.directory rs i)->i<=k<i+L.total rs.
Proof. induction rs;intros i p k H;[contradiction|];apply in_app_or in H as[A|B];
 change(i<=k<i+(ClosedTarget.size(L.term a)+L.total rs)).
 - pose proof(@locate_range a i p k A);lia.
 - specialize(IHrs _ _ _ B);lia.
Qed.
Lemma offset_fits f w:2*L.lib_size f<=2^w->forall p k,In(p,k)(RadixJointInput.positions f)->k<2^w.
Proof. intros Cap p k Here;unfold RadixJointInput.positions,RadixJointInput.args in Here;rewrite <-in_rev in Here;
 pose proof(@directory_range (L.roots f 0 []) 0 p k Here);pose proof(L.file_budget f 0 []);cbn[L.total fold_right]in *;lia. Qed.
Lemma position_count f:length(RadixJointInput.positions f)<=L.lib_size f.
Proof. pose proof(Permutation_length(same_sites f))as Len;rewrite !length_map in Len;rewrite <-Len.
 destruct(file_unique f 0) as[N Bounds];apply Nat.le_trans with(length(seq 0(L.lib_size f)));
 [rewrite <-(length_map (@fst nat code)(L.records f 0));apply NoDup_incl_length;[exact N|intros p In0;apply in_seq;apply Bounds,In0]|rewrite length_seq;lia]. Qed.
