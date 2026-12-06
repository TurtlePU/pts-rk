(** Find a finite range for all the existential tower certificates and for
    every bounded witness under the published trace's literal cut guards. *)
From Stdlib Require Import Arith.PeanoNat Lia Logic.ConstructiveEpsilon.
From PTSrk.NormalizationComplexity Require Bounds.
From PTSrk.SelfConsistency Require Import ArithmeticTowerSyntax ArithmeticTowerPacking
  ArithmeticDoubleTowerDomain ArithmeticDomainSyntax ArithmeticScopedRenaming
  ArithmeticHalvingDeductions.
From DirectWitness Require Observation.
From DirectWindow Require Import Window.
Import E.
Module D := ArithmeticDoubleTowerDomain.ArithmeticDoubleTowerDomain.
Module T := ArithmeticTowerSyntax.ArithmeticTowerSyntax.
Module P := ArithmeticTowerPacking.ArithmeticTowerPacking.
Module S := ArithmeticDomainSyntax.ArithmeticDomainSyntax.

Inductive positive : formula -> Type :=
| matrix a : bounded a -> positive a
| joint a b : positive a -> positive b -> positive (And a b)
| some a : positive a -> positive (Ex a).

Fixpoint ready {a} (p:positive a) (m r:nat) (v:nat->nat) := match p with
| matrix b _ => (envelope m b <=? r) && read r v b
| joint _ _ l h => ready l m r v && ready h m r v
| some _ q => negb (Observation.scan
    (fun x=>negb (ready q (Nat.max m x) r (extend x v))) r)
end%bool.
Lemma raised m v x : inside m v -> inside (Nat.max m x) (extend x v).
Proof. intro env;apply extend_inside;[intro i;specialize(env i)|];lia. Qed.

Theorem stable {a} (p:positive a) : forall m r v, inside m v ->
 ready p m r v=true -> forall s,r<=s -> read s v a=true.
Proof.
 induction p as [a bounded|a b l ih h jh|a q ih];intros m r v env yes s grows.
 - apply Bool.andb_true_iff in yes as [room read_r];apply Nat.leb_le in room.
   apply (bounded_exact a bounded m s v env ltac:(lia)).
   exact(proj1(bounded_exact a bounded m r v env room)read_r).
 - apply Bool.andb_true_iff in yes as [left right];apply and_read;split;eauto.
 - cbn [ready] in yes;apply Observation.scan_some in yes as [x [fit row]].
   apply ex_read;exists x;split;[lia|];eapply ih;eauto using raised.
Qed.
Lemma eventually {a} (p:positive a) : forall m v, inside m v -> holds v a ->
 exists r, forall s,r<=s -> ready p m s v=true.
Proof.
 induction p as [a bounded|a b l ih h jh|a q ih];intros m v env yes.
 - exists(envelope m a);intros s paid;apply Bool.andb_true_iff;split.
   + now apply Nat.leb_le.
   + now apply (bounded_exact a bounded m s v env paid).
 - destruct yes as [ltrue rtrue]. destruct(ih m v env ltrue)as [r ok].
   destruct(jh m v env rtrue)as [t done]. exists(Nat.max r t);intros s fit.
   apply Bool.andb_true_iff;split;[apply ok|apply done];lia.
 - destruct yes as [x selected]. destruct(ih _ _ (raised m v x env) selected)as [r ok].
   exists(Nat.max x r);intros s fit. apply Observation.scan_some;exists x;split;[lia|apply ok;lia].
Qed.
Definition domain_plan : positive D.domain.
Proof.
 unfold D.domain;rewrite (ArithmeticScopedRenaming.ArithmeticScopedRenaming.unary_zero
   T.tower_domain T.domain_scope).
 apply some,joint.
 - apply matrix;unfold ArithmeticHalvingDeductions.ArithmeticHalvingDeductions.half;repeat constructor.
 - unfold T.tower_domain,T.tower;do 4 apply some;apply matrix,T.tower_matrix_bounded.
Defined.
Lemma standard n : holds (fun _=>n) D.domain.
Proof.
 apply D.standard_domain;exists(Bounds.tower (n/2) 2);apply P.tower_realize;reflexivity.
Qed.
Definition certificate n : {r | ready domain_plan n r (fun _=>n)=true}.
Proof.
 apply constructive_indefinite_ground_description_nat;[intro r;apply Bool.bool_dec|].
 destruct(eventually domain_plan n (fun _=>n) (fun _=>Nat.le_refl _) (standard n))as [r hr].
 exists r;apply hr;lia.
Defined.
Fixpoint radius n := match n with
| 0=>proj1_sig(certificate 0)
| S i=>Nat.max (S i) (Nat.max (radius i) (proj1_sig(certificate (S i))))
end.
Lemma covers n : n<=radius n /\ forall i,i<=n -> proj1_sig(certificate i)<=radius n.
Proof.
 induction n as [|n [fit all]];split;cbn [radius];try lia.
 - intros i h;replace i with 0 by lia;lia.
 - intros i h;destruct(Nat.eq_dec i(S n));[subst|specialize(all i ltac:(lia))];lia.
Qed.
Lemma membership n r v i : n<=r -> radius n<=r -> v i<=n ->
 read r v (S.domain_at D.domain i)=true.
Proof.
 intros _ paid inside_i. unfold S.domain_at.
 rewrite (read_renamed D.domain r v (fun _=>v i) (fun _=>i) (fun _=>eq_refl)).
 eapply stable;[intro;apply Nat.le_refl|apply(proj2_sig(certificate (v i)))|].
 pose proof(proj2(covers n)(v i) inside_i);lia.
Qed.
Print Assumptions certificate.
Print Assumptions membership.
