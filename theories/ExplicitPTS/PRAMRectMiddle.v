From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMClosed PRAMClassifyProgram PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMProbeLevels PRAMCandidate PRAMRetain.
Import ListNotations.

Definition metadata q n:=seed q++PRAMProbeLevels.levels q (scan_depth n)++[scope_result q n].
Lemma metadata_keep q n s p:(p<233 \/238<p)->forall i,semantics (metadata q n) s p i=s p i.
Proof. intros P i;unfold metadata;rewrite !semantics_cat;cbn [semantics];unfold scope_result;rewrite at_other,levels_keep by lia;
 unfold seed;cbn [semantics];rewrite !at_other by lia;reflexivity. Qed.
Definition minima n top levels (s:store):=forall k j,k<=scan_depth n->j<n->
 s 307 (k*n+j)=PRAMClosed.minimum top levels k j.
Lemma prepared_candidate q n top levels s r:
 r<q->let a:=candidate_address s r in let v:=candidate_length s r in
 Nat.log2 v<=scan_depth n->minima n top levels s->
 (s 217 r<>0->s 232 r<>s 217 r->s 232 r<s 224 r->0<v /\a+v<=n)->
 let z:=semantics (metadata q n) s in z 234 r=a /\z 235 r=v /\z 236 r=Nat.log2 v /\z 237 r=2^Nat.log2 v /\
 z 238 r=candidate_tag top levels (s 232 r) (s 217 r) (s 224 r) a v (s 97 a).
Proof.
 intros R a v Bound Bank Valid z;set (p:=semantics (seed q) s);set (u:=semantics (PRAMProbeLevels.levels q (scan_depth n)) p).
 assert (Keep:forall k,k<233 \/235<k->forall i,p k i=s k i) by (intros k K i;unfold p,seed;cbn [semantics];rewrite !at_other by lia;reflexivity).
 assert (Old:forall k,k<>236->k<>237->forall i,u k i=p k i) by (intros;apply levels_keep;auto).
 destruct (seed_takes q s r R) as [Flag [Addr Len]];fold p a v in Flag,Addr,Len.
 destruct (levels_exact q (scan_depth n) p r R) as [Lev Pow];fold u in Lev,Pow;rewrite Len,Nat.min_r in Lev,Pow by exact Bound.
 assert (Result:z=step (scope_result q n) u) by (unfold z,metadata;now rewrite !semantics_cat).
 rewrite Result;unfold scope_result at 1 2 3 4;rewrite !at_other by lia;rewrite (Old 234),(Old 235),Addr,Len by lia;
 repeat split;auto.
 assert (Tag:step (scope_result q n) u 238 r=candidate_tag top levels (u 232 r) (u 217 r) (u 224 r) a (u 235 r) (u 97 a)).
 { apply scope_result_reads;auto.
   - rewrite (Old 233),(Old 232),(Old 217) by lia;rewrite (Keep 232),(Keep 217) by lia;exact Flag.
   - rewrite Old by lia;exact Addr.
   - rewrite (Old 235),Len by lia;exact Lev.
   - rewrite (Old 235),Len by lia;exact Pow.
   - rewrite (Old 217),(Old 232),(Old 224),(Old 235),Len by lia;rewrite (Keep 217),(Keep 232),(Keep 224) by lia;intros Good Hole Inside j J;rewrite Old,Keep by lia;
     apply Bank;auto;destruct (Valid Good Hole Inside) as [V Size];destruct J as [J|J];subst j;try lia;
     pose proof (Nat.pow_nonzero 2 (Nat.log2 v) ltac:(lia));lia. }
 rewrite Tag,!Old,Len by lia;rewrite !Keep by lia;reflexivity.
Qed.
