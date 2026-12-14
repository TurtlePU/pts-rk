From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactRecords CompactMachine CompactScope RecordRequests RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryForest RadixOrdinarySites RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryBudget RadixArgumentLayout RadixArgumentSites RadixPositionTable RadixJointInput RadixPoolPlacement.
Import ListNotations.
Set Implicit Arguments.
Definition args lib:=RadixArgumentLayout.roots lib 0 [].
Definition offset lib:=RadixArgumentLayout.total(args lib).
Definition cover_rows x lib:=rev(RadixArgumentLayout.locate(project x 0)(offset lib)).
Definition links x lib:=cover_rows x lib++RadixJointInput.positions lib.
Lemma dir_app l:forall r i,RadixArgumentLayout.directory(l++r)i=RadixArgumentLayout.directory l i++RadixArgumentLayout.directory r(i+RadixArgumentLayout.total l).
Proof. induction l;intros r i;cbn [List.app RadixArgumentLayout.directory];[unfold RadixArgumentLayout.total;cbn;now rewrite Nat.add_0_r|];rewrite IHl,app_assoc;unfold RadixArgumentLayout.total,RadixArgumentLayout.tokens;cbn[fold_right];now rewrite Nat.add_assoc. Qed.
Lemma roots_app f:forall i l r,RadixArgumentLayout.roots f i(l++r)=RadixArgumentLayout.roots f i l++r.
Proof. induction f;intros i l r;cbn [RadixArgumentLayout.roots];rewrite ?IHf,?RadixArgumentLayout.side_app;reflexivity. Qed.
Lemma forest lib x:RadixOrdinaryBudget.roots lib x=args lib++[project x 0].
Proof. unfold RadixOrdinaryBudget.roots,args;exact(roots_app lib 0 [] [project x 0]). Qed.
Theorem encoded_directory x lib:rev(RadixArgumentLayout.directory(RadixOrdinaryBudget.roots lib x)0)=links x lib.
Proof. rewrite forest,dir_app,rev_app_distr;unfold links,cover_rows,offset,RadixJointInput.positions,RadixJointInput.args,args;cbn [RadixArgumentLayout.directory Nat.add];now rewrite app_nil_r. Qed.
Lemma owners x:forall i k,map(@fst nat nat)(RadixArgumentLayout.locate(project x i)k)=seq i(count x).
Proof. induction x;intros i k;cbn [project RadixArgumentLayout.locate map fst];rewrite ?map_app,?map_app,?map_app;
 rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;unfold count at -1;cbn [logical nodes seq];f_equal;
 repeat first[rewrite <-seq_app|rewrite Nat.add_assoc];reflexivity. Qed.
Lemma nat_keys w i n ps:map(@fst nat nat)ps=seq i n->i+n<=2^w->NoDup(map(RadixPositionTable.raw_key w)ps).
Proof. intros Keys Fit;unfold RadixPositionTable.raw_key;rewrite <-(map_map (@fst nat nat)(digits w)),Keys;apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup];intros a b A B E;apply in_seq in A,B;apply(f_equal number)in E;rewrite !digits_number in E by lia;exact E. Qed.
Lemma cover_distinct w x lib:count x<=2^w->NoDup(map(RadixPositionTable.raw_key w)(cover_rows x lib)).
Proof. intro Fit;unfold cover_rows;rewrite map_rev;apply NoDup_rev;apply(@nat_keys w 0(count x));[apply owners|exact Fit]. Qed.
Lemma proof_record xs c:forall i p t,placed xs i(proof_node c)->In(p,t)(RadixArgumentLayout.labels c i)->placed xs p(proof_node t).
Proof. induction c;intros i p t P H;cbn [RadixArgumentLayout.labels]in H;destruct H as[E|H];try(injection E as <- <-;exact P);try contradiction;
 pose proof(children_placed _ _ _ P)as Kids;cbn [proof_node children_of situated]in Kids;repeat match goal with F:_ /\ _|-_=>destruct F end;
 try(apply in_app_or in H as[H|H]).
 all:cbn [RadixArgumentLayout.proof_left RadixArgumentLayout.proof_right]in H;match type of H with In _ (RadixArgumentLayout.labels ?c ?j)=>match goal with IH:forall k p t,placed _ k(proof_node c)->_->_|-_=>exact(IH j p t ltac:(eassumption) H)end end. Qed.
Lemma file_record xs f:forall i p c,placed xs i(library_node f)->In(p,c)(RadixArgumentLayout.records f i)->placed xs p(proof_node c).
Proof. induction f;intros i p t P H;[contradiction|];pose proof(children_placed _ _ _ P)as Kids;cbn[library_node children_of situated]in Kids;destruct Kids as[prev[code _]];cbn[RadixArgumentLayout.records]in H;apply in_app_or in H as[H|H];[eapply proof_record;[exact code|exact H]|eapply IHf;eassumption]. Qed.
Lemma disjoint xs lib p t:placed xs 0(library_node lib)->placed xs p(raw_node t)->~In p(map(@fst nat nat)(RadixJointInput.positions lib)).
Proof. intros File Raw H;apply(Permutation_in _ (Permutation_sym(RadixArgumentSites.same_sites lib)))in H;apply in_map_iff in H as[[q c][<- E]];cbn [fst]in Raw;
 pose proof(@file_record xs lib 0 q c File E)as P;pose proof(shared_tag Raw P)as H;destruct t,c;try destruct name;try destruct o;discriminate. Qed.
Lemma fill_app w a b t:RadixPositionTable.raw_fill w(a++b)t=RadixPositionTable.raw_fill w b(RadixPositionTable.raw_fill w a t).
Proof. revert t;induction a;intros;cbn [List.app RadixPositionTable.raw_fill];auto. Qed.
Lemma keeps w xs t:RadixRAMTrie.fits w t->RadixRAMTrie.fits w(RadixPositionTable.raw_fill w xs t).
Proof. intro F;rewrite RadixPositionTable.raw_as_fill;apply RadixPositionTable.fill_keeps;[rewrite Forall_map;apply Forall_forall;intros;apply digits_length|exact F]. Qed.
Definition database w x lib:=RadixPositionTable.raw_fill w(links x lib)RadixRAMTrie.Empty.
Lemma proof_lookup w x lib z:RadixArgumentLayout.lib_size lib<=2^w->In z(RadixJointInput.positions lib)->RadixRAMTrie.read(RadixPositionTable.raw_key w z)(database w x lib)=Some(RadixPositionTable.raw_value w z).
Proof. intros Fit At;unfold database,links;rewrite fill_app,RadixPositionTable.raw_as_fill;apply(@RadixPositionTable.lookup _ w _ (RadixPositionTable.raw_entry w z));[rewrite Forall_map;apply Forall_forall;intros;apply digits_length|unfold RadixPositionTable.keys;rewrite map_map;apply RadixPositionTable.raw_keys,Fit|apply keeps,RadixRAMTrie.empty|apply in_map,At]. Qed.
Lemma ordinary_lookup w x xs lib p t k:logical x=library_node lib->placed xs 0(library_node lib)->placed xs p(raw_node t)->count x<=2^w->p<count x->In(p,k)(cover_rows x lib)->
 RadixRAMTrie.read(digits w p)(database w x lib)=Some(RadixPositionTable.raw_value w(p,k)).
Proof. intros Shape File Raw Fit Bound At;unfold database,links;rewrite fill_app,RadixPositionTable.raw_as_fill;
 rewrite(@RadixPositionTable.untouched (map(RadixPositionTable.raw_entry w)(RadixJointInput.positions lib))w _ (digits w p));
 [exact(@RadixPositionTable.raw_lookup _ w(p,k)(cover_distinct _ _ _ Fit)At)|rewrite Forall_map;apply Forall_forall;intros;apply digits_length|apply keeps,RadixRAMTrie.empty|apply digits_length|].
 intro Hit;unfold RadixPositionTable.keys in Hit;rewrite map_map in Hit;change(In(digits w p)(map(RadixPositionTable.raw_key w)(RadixJointInput.positions lib)))in Hit;
 apply in_map_iff in Hit as[[j s][H E]];unfold RadixPositionTable.raw_key in H;cbn[fst]in H;apply(f_equal number)in H;
 assert(J:j<RadixArgumentLayout.lib_size lib)by(pose proof(in_map (@fst nat nat)(RadixJointInput.positions lib)(j,s) E)as M;apply(Permutation_in _ (Permutation_sym(RadixArgumentSites.same_sites lib)))in M;exact(proj2(proj2(RadixArgumentSites.file_unique lib 0)j M))).
 assert(N:RadixArgumentLayout.lib_size lib=count x)by(exact(f_equal nodes(eq_sym Shape)));rewrite !digits_number in H by lia;subst j;apply(@disjoint xs lib p t File Raw);exact(in_map (@fst nat nat)(RadixJointInput.positions lib)(p,s)E). Qed.
Print Assumptions ordinary_lookup.
