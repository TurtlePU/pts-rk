From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetExchange NetControl NetNativeRules NetNativeReturns.
Import ListNotations.

(** The answer wire of a waiting frame faces its child's return agent.
    A binary frame initially faces its left input; its other input is an
    auxiliary wire. In that position the right subnet also reduces. *)
Definition activate c x xs:=match inspect x with Some(h,ch)=>option_map(instantiate(ch++xs))(job_rule c h)|None=>None end.
Definition resume k xs:=option_map(instantiate(post_slots k++xs))(return_rule k(length xs)).
Definition combine k xs ys:=option_map(instantiate(xs++ys))(join_rule k(length xs)(length ys)).
Fixpoint parallel t:=match t with Done _=>(t,0)|Job c x xs=>interaction t(activate c x xs)
 |Wait k(Done xs)=>interaction t(resume k xs)|Wait k n=>let '(u,w):=parallel n in(Wait k u,w)
 |Join k l r=>let '(s,v):=parallel r in match l with Done xs=>(Waiting k xs s,S v)|_=>let '(u,w):=parallel l in(Join k u s,w+v)end
 |Waiting k xs(Done ys)=>interaction t(combine k xs ys)|Waiting k xs r=>let '(u,w):=parallel r in(Waiting k xs u,w)end.
Lemma substituted env t:typed(instantiate env t)=typed t.
Proof. induction t;cbn [typed instantiate];rewrite ?length_map,?IHt,?IHt1,?IHt2;reflexivity. Qed.
Lemma activated c t xs:length xs=registers c->invoke c t xs=activate c t xs.
Proof. intro X;unfold activate;destruct(inspect t)as [[h ch]|]eqn:H;[eapply job_exact;eassumption|destruct t;try discriminate;destruct c;reflexivity]. Qed.
Lemma functional t:typed t=true->parallel t=tick t.
Proof. induction t as [xs|c x xs|k m IH|k l L r R|k xs r IH];cbn [typed];intro H.
 - reflexivity.
 - cbn [tick parallel];rewrite <-activated by(now apply Nat.eqb_eq);reflexivity.
 - specialize(IH H);destruct m;cbn [parallel tick] in IH |- *;try (rewrite IH;reflexivity). unfold resume;rewrite <-return_exact by(now apply Nat.leb_le);reflexivity.
 - apply Bool.andb_true_iff in H as [A B];cbn [tick parallel];rewrite (R B);destruct(tick r);specialize(L A);destruct l;cbn [parallel tick] in L |- *;try reflexivity;now rewrite L.
 - apply Bool.andb_true_iff in H as [A B];specialize(IH B);destruct r;cbn [tick parallel] in IH |- *;try(rewrite IH;reflexivity). unfold combine;rewrite <-join_exact by(now apply Nat.leb_le);reflexivity. Qed.
Lemma install old env n q:typed old=true->tested n q=true->typed(fst(interaction old(option_map(instantiate env)q)))=true.
Proof. intros O T;destruct q;cbn [interaction option_map fst];[rewrite substituted;exact(proj2(proj2(sound _ _ T)))|exact O]. Qed.
Definition active t:=forall out,t<>Done out.
Lemma returns t:{xs|t=Done xs}+{active t}. Proof. destruct t;[left;eexists;reflexivity|..];right;intros x H;discriminate. Qed.
Lemma push_wait k t:active t->parallel(Wait k t)=let '(s,v):=parallel t in(Wait k s,v).
Proof. destruct t;intro H;try reflexivity;exfalso;eapply H;reflexivity. Qed.
Lemma push_right k xs t:active t->parallel(Waiting k xs t)=let '(s,v):=parallel t in(Waiting k xs s,v).
Proof. destruct t;intro H;try reflexivity;exfalso;eapply H;reflexivity. Qed.
Lemma push_both k l r:active l->parallel(Join k l r)=let '(q,v):=parallel r in let '(p,w):=parallel l in(Join k p q,w+v).
Proof. destruct l;intro H;try reflexivity;exfalso;eapply H;reflexivity. Qed.
Lemma preserved t:typed t=true->typed(fst(parallel t))=true.
Proof. induction t as [xs|c x xs|k m IH|k l L r R|k xs r IH];intro H.
 - exact H.
 - cbn [parallel];unfold activate;destruct(inspect x)as [[h ch]|];[apply install with(n:=arity h+registers c);[exact H|exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)checked_jobs c(in_controls c)) h(all_heads h))]|exact H].
 - change(typed m=true)in H;specialize(IH H);destruct(returns m)as [[xs ->]|A].
   + cbn [parallel];unfold resume;apply install with(n:=length(post_slots k)+length xs);[exact H|].
     pose proof(proj1(forallb_forall _ _)return_table _ (post_member k))as Z;pose proof(proj1(forallb_forall _ _) Z _ (tuple_sizes (length xs) ltac:(now apply Nat.leb_le)))as Q;unfold returned_fee,return_rule in Q;rewrite shape_again,shape_slots in Q;exact Q.
   + rewrite push_wait by exact A;destruct(parallel m);exact IH.
 - cbn [typed] in H;apply Bool.andb_true_iff in H as [A B];specialize(L A);specialize(R B);destruct(returns l)as [[xs ->]|Run].
   + cbn [parallel];destruct(parallel r);apply Bool.andb_true_iff;exact(conj A R).
   + rewrite push_both by exact Run;destruct(parallel l), (parallel r);apply Bool.andb_true_iff;exact(conj L R).
 - cbn [typed] in H;apply Bool.andb_true_iff in H as [A B];specialize(IH B);destruct(returns r)as [[ys ->]|R].
   + cbn [parallel];unfold combine;apply install with(n:=length xs+length ys);[apply Bool.andb_true_iff;exact(conj A B)|].
     pose proof(proj1(forallb_forall _ _)join_table k(join_member k))as P;pose proof(proj1(forallb_forall _ _)P _ (tuple_sizes (length xs) ltac:(now apply Nat.leb_le)))as Q;exact(proj1(forallb_forall _ _)Q _ (tuple_sizes (length ys) ltac:(now apply Nat.leb_le))).
   + rewrite push_right by exact R;destruct(parallel r);apply Bool.andb_true_iff;exact(conj A IH). Qed.
Inductive execution:task->nat->nat->list tree->Prop:=answer xs:execution(Done xs)0 0 xs
 |contract t s d w v xs:(forall out,t<>Done out)->parallel t=(s,v)->execution s d w xs->execution t(S d)(v+w)xs.
Theorem physical t d v xs:trace t d v xs->typed t=true->execution t d v xs.
Proof. induction 1 as [out|t s d w v xs Live Tick Trail IH];intro Good;[constructor|]. pose proof(functional _ Good)as F;pose proof(preserved _ Good)as P;rewrite F,Tick in P;cbn in P;eapply contract with(s:=s)(v:=v);[exact Live|rewrite F;exact Tick|exact(IH P)]. Qed.
