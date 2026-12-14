(** A standard finite graph has a two-number divisibility code. The receipt
    covers all queries in the rectangle, including absent entries. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
Import ListNotations.

Definition address i v := (i+v)*(i+v)+i.
Lemma address_inj i v j u : address i v = address j u -> i=j /\ v=u.
Proof. unfold address;intro E;destruct (Nat.lt_trichotomy (i+v)(j+u))as [L|[L|L]];nia. Qed.
Definition divisor c p := S (S p*c).
Fixpoint factorial n := match n with 0=>1|S k=>S k*factorial k end.
Lemma factorial_positive n : 0<factorial n.
Proof. induction n;cbn;nia. Qed.
Lemma factorial_multiple k n : 0<k<=n -> Nat.divide k (factorial n).
Proof. induction n;intro H;[lia|]. cbn [factorial].
 destruct(Nat.eq_dec k(S n))as [->|N].
 - exists(factorial n);nia.
 - destruct(IHn ltac:(lia))as [z E];exists(S n*z);nia.
Qed.
Lemma coprime c i j (H:i<j) (D:Nat.divide(j-i)c):Nat.gcd(divisor c i)(divisor c j)=1.
Proof.
 set(d:=Nat.gcd(divisor c i)(divisor c j)).
 assert(I:Nat.divide d(divisor c i))by apply Nat.gcd_divide_l.
 assert(J:Nat.divide d(divisor c j))by apply Nat.gcd_divide_r.
 assert(A:Nat.gcd d c=1).
 { apply Nat.divide_1_r. set(h:=Nat.gcd d c).
   assert(B:Nat.divide h(divisor c i))by(eapply Nat.divide_trans;[apply Nat.gcd_divide_l|exact I]).
   pose proof(Nat.gcd_divide_r d c)as C;fold h in C.
   replace 1 with (divisor c i - (S i*c)) by(unfold divisor;lia).
   apply Nat.divide_sub_r;auto. destruct C as [z Hz];exists(S i*z);nia. }
 assert(Diff:Nat.divide d(c*(j-i))).
 { replace (c*(j-i)) with (divisor c j-divisor c i) by(unfold divisor;nia).
   apply Nat.divide_sub_r;assumption. }
 pose proof(Nat.gauss d c (j-i) Diff A)as E.
 assert(B:Nat.divide d c)by(eapply Nat.divide_trans;eauto).
 change(d=1);apply Nat.divide_1_r;rewrite <-A;apply Nat.gcd_greatest;auto using Nat.divide_refl.
Qed.
Fixpoint pack c (keys:list nat) :=
 match keys with []=>1|k::ks=>divisor c k*pack c ks end.
Lemma read_pack c L keys p (C:0<c)(P:p<=L)
 (period:forall h,0<h<=L->Nat.divide h c)(small:Forall (fun k=>k<=L) keys):
 Nat.divide (divisor c p)(pack c keys) <-> In p keys.
Proof.
 induction small as [|k ks K small IH];cbn [pack In].
 - split;[intro D;apply Nat.divide_1_r in D;unfold divisor in D;nia|contradiction].
 - destruct(Nat.eq_dec p k)as [->|N].
   + split;[auto|intros _;exists(pack c ks);nia].
   + assert(E:Nat.gcd(divisor c p)(divisor c k)=1).
     { destruct(Nat.lt_ge_cases p k);[apply coprime|rewrite Nat.gcd_comm;apply coprime];try lia;apply period;lia. }
     split;[intro D;right;apply IH,(Nat.gauss _ _ _ D E)|].
     intros [<-|H];[contradiction|apply IH in H;destruct H as [z Hz];exists(divisor c k*z);nia].
Qed.
Definition keys top f := map(fun i=>address i(f i))(seq 0 (S top)).
Theorem encode top limit f (bound:forall i,i<=top->f i<=limit):
 exists c b, forall i v,i<=top->v<=limit->
 (Nat.divide(divisor c(address i v)) b <-> v=f i).
Proof.
 set(L:=address top limit). exists(factorial L),(pack(factorial L)(keys top f)).
 intros i v I V. rewrite(read_pack _ L).
 - unfold keys;rewrite in_map_iff. split.
   + intros [j [E _]];apply address_inj in E as [-> E];auto.
   + intro E;exists i;split;[congruence|apply in_seq;lia].
 - apply factorial_positive.
 - unfold L,address;nia.
 - exact(fun h=>factorial_multiple h L).
 - apply Forall_forall;intros x H;unfold keys in H;apply in_map_iff in H as [j [<- H]].
   apply in_seq in H;specialize(bound j ltac:(lia));unfold L,address;nia.
Qed.
Print Assumptions encode.
