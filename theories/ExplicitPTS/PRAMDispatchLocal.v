From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetDispatcher NetProbeRules NetDispatchSites
 PRAMPatternRules PRAMDispatchSubstitution PRAMDispatchTemplates.
Import ListNotations.
Definition slots k:=match k with forward _ _ _ _ t v|reverse _ _ t v=>t+v|_=>1 end.
Definition inputs k h:=match k,h with forward _ _ _ _ (S t) v,positive q=>arity q+t+v|_,_=>slots k end.
Lemma ranges t v:seq 0 t++seq t v=seq 0(t+v).
Proof. rewrite(seq_app t v 0);reflexivity. Qed.
Lemma plain_edges k:edges(plain k)=seq 0(slots k).
Proof. destruct k;try reflexivity;unfold edges;cbn [plain roots slots];rewrite flat_map_app,!link_edges;apply ranges. Qed.
Lemma entry_edges k h:edges(template k h)=seq 0(inputs k h).
Proof. destruct h as [|q];[rewrite opaque_template;destruct k;try destruct todo;apply plain_edges|].
 destruct k;try destruct todo;try solve[apply plain_edges|reflexivity].
 unfold edges;cbn [template roots inputs List.app flat_map];rewrite head_edges,flat_map_app,!link_edges,NetProbeRules.edges;reflexivity. Qed.
Lemma link_nodes k n z:fold_right Nat.add z (map agents(links k n))=z.
Proof. revert k;induction n;intros;[reflexivity|apply IHn]. Qed.
Lemma plain_size k:size(plain k)=0. Proof. destruct k;try reflexivity;unfold size;cbn [plain roots];rewrite map_app,fold_right_app,!link_nodes;reflexivity. Qed.
Lemma entry_size k h:size(template k h)<=1.
Proof. destruct h as [|q];[rewrite opaque_template,plain_size;lia|].
 destruct k as [ps|p ps ins prev t v|ps prev t v| | ];[exact(Nat.le_0_l _)| | |exact(Nat.le_0_l _)|exact(Nat.le_0_l _)].
 - destruct t as [|t].
   + change(size(plain(forward p ps ins prev 0 v))<=1);rewrite plain_size;lia.
   + unfold size;cbn [template roots List.app map fold_right];rewrite head_size,map_app,fold_right_app,!link_nodes;lia.
 - change(size(plain(reverse ps prev t v))<=1);rewrite plain_size;lia. Qed.
Definition closed s:=edges s=[].
Lemma visible s:closed s->head_ready s.
Proof. destruct s as [|p ps [|[|h] cs] seen [|x ts] vs| | | ];try solve[exact(fun _=>I)].
 intro C;destruct x;try solve[eexists;eexists;reflexivity];unfold closed,edges in C;discriminate. Qed.
Lemma remains stock s:Forall PRAMPatternRules.linear stock->NetDispatchSites.valid stock s->closed s->closed(step s).
Proof. intros L V X;pose proof(PRAMDispatchSubstitution.conservation s(valid_stock _ _ L V)(valid_ports _ _ V))as H;
 unfold closed in *;rewrite X in H;apply Permutation_nil,Permutation_sym,H. Qed.
Lemma invariant stock x n s:Forall PRAMPatternRules.linear stock->wires x=[]->steps(search stock x)n s->
 NetDispatchSites.valid stock s /\closed s.
Proof. intros L X;assert(V:NetDispatchSites.valid stock(search stock x))by(exists [];reflexivity);
 assert(C:closed(search stock x))by(unfold closed,edges;cbn [roots flat_map List.app];rewrite X;reflexivity).
 generalize dependent(search stock x);intros b Y Z Tr;induction Tr;[auto|apply IHTr;[now apply preserved|eapply remains;eassumption]]. Qed.
Theorem reachable stock x n s:Forall PRAMPatternRules.linear stock->wires x=[]->steps(search stock x)n s->
 exists k h env rhs,k=site s /\In(k,h)(PRAMDispatchTemplates.table stock) /\capture s=Some(h,env) /\rule k h=Some rhs /\
 substitute env(template k h)=s /\substitute env rhs=step s /\Permutation(edges rhs)(seq 0(inputs k h)) /\size(template k h)<=1 /\size rhs<=created stock.
Proof. intros L X T;destruct(invariant _ _ _ _ L X T)as [V C];destruct(actual _ _ L V(visible s C))as [k[h[env[rhs [S[I[F[R[P Q]]]]]]]]];
 destruct(linear_rule _ _ _ _ I R)as [Lin Bound];rewrite entry_edges in Lin;exists k,h,env,rhs;intuition auto using entry_size. Qed.
