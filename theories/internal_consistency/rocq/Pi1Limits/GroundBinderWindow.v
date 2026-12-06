(** A numerical window for either implementation of a bounded quantifier.
    The input prices count the actual unshared proofs. No maximization over
    valuations or proof terms is used. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFoundations.
From Pi1Limits Require Import GroundProofArguments GroundBinderPrice GroundBinderMatrix
 GroundBinderClosed GroundOpenTransport GroundProofSequent GroundOpenCases.
From Pi1Limits Require GroundBinderEvaluated GroundBinderEstimate GroundBinderValue GroundBinderBudget
 GroundBinderPick GroundBinderLiteral GroundBinderDecision GroundProofAtoms
 GroundOpenRange GroundDegreeBoundedSize GroundDegreeBoundedSizeLeaves GroundDegreeTableSize.
Import DirectRKernel.Core Structural Codes FirstOrder Foundations.
Unset Implicit Arguments.
Local Abbreviation mag := GroundBinderEstimate.magnitude.
Local Abbreviation value := GroundProofAtoms.value.
Local Abbreviation largest := GroundBinderDecision.largest.

Definition numeral_fee M:=S(nodes Codes.zero+M*S(nodes Codes.successor)).
Definition guard_fee M:=coefficient*(S M)^2.
Lemma number i M (small:i<=M):nodes(Codes.numeral i)<=numeral_fee M.
Proof. unfold numeral_fee;rewrite num_size;apply Nat.le_trans with(m:=nodes Codes.zero+M*S(nodes Codes.successor));
 [apply Nat.add_le_mono_l,Nat.mul_le_mono_r,small|lia]. Qed.
Lemma guard i M (small:i<=M):nodes(admitted_numeral i)<=guard_fee M.
Proof. apply Nat.le_trans with(m:=coefficient*(S i)^2);[apply good_size|].
 unfold guard_fee;apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia. Qed.

Lemma args {n} k (env ge:Fin k->Term nat n) A B
 (a:forall i,nodes(env i)<=A)(b:forall i,nodes(ge i)<=B):
 argument_cost k env ge<=k*(A+B+2).
Proof. revert env ge a b;induction k;intros env ge a b;cbn [argument_cost Nat.mul];[lia|].
 specialize(IHk (fun i=>env(fsucc i))(fun i=>ge(fsucc i))(fun i=>a(fsucc i))(fun i=>b(fsucc i))).
 specialize(a fzero);specialize(b fzero);lia. Qed.

Definition case_fee {k} (p:formula(S k)) sign M N L :=
 GroundDegreeBoundedSize.budget N+1+1+1+3+
 S N*(1+nodes(operator _ _ _ (conflict (retained p)(negb sign)))+
      k*(numeral_fee M+guard_fee M+2)+1+1+2+3*coefficient*(S N)^2+2+(1+L+2)).
Definition bytes {k} (p:formula(S k)) sign M N L :=
 S(nodes Domain+S(nodes adm+S(nodes(upper N)+S(nodes(template(signed(negb sign)p))*numeral_fee M+
   case_fee p sign M N L)))).

Lemma bytes_paid {k} (p:formula(S k)) sign v M N L (fit:forall i,v i<=M):
 bytes_bound p sign v N L<=bytes p sign M N L.
Proof.
 assert(point:nodes(sign_at p (negb sign) v x)<=nodes(template(signed(negb sign)p))*numeral_fee M).
 { unfold sign_at;rewrite <-GroundBinderPrice.instance;apply nodes_replace.
   - unfold numeral_fee;lia.
   - intro j;dependent elimination j as[fzero|fsucc i].
     + change(1<=numeral_fee M);unfold numeral_fee;lia.
     + change(nodes(@lift_closed 3(Codes.numeral(v i)))<=numeral_fee M).
       rewrite GroundDegreeTableSize.lift_size;apply number,fit. }
 assert(port:argument_cost k (fun j=>shift(@digits 3 k v j))(fun j=>shift(@guards 3 k v j))
              <=k*(numeral_fee M+guard_fee M+2)).
 { apply args;intro j;rewrite GroundDegreeTableSize.shift_size;unfold digits,guards;
   rewrite GroundDegreeTableSize.lift_size;[apply number|apply guard];apply fit. }
 unfold bytes_bound,bytes,GroundOpenRange.budget,case_fee.
 do 3 (apply le_n_S;apply Nat.add_le_mono_l).
 apply le_n_S,Nat.add_le_mono;[exact point|].
 apply Nat.add_le_mono;[reflexivity|apply Nat.mul_le_mono_l].
 do 5 apply Nat.add_le_mono_r.
 apply Nat.add_le_mono_r,Nat.add_le_mono_l;exact port.
Qed.

Definition all_at {k} (p:formula(S k)) sign (b:FirstOrder.term k) M N L :=
 nodes(GroundBinderLiteral.program p sign b)+S k*(3*coefficient*(S(Nat.max M (mag b M)))^2+2)
 +GroundBinderEstimate.budget b M+2+bytes p sign M N L.
Definition pick_at {k} (p:formula(S k)) sign (b:FirstOrder.term k) M N L :=
 nodes(GroundBinderPick.program p sign b)+S(S k)*(3*coefficient*(S(N+M))^2+2)+
 GroundBinderEstimate.budget b M+S N*GroundDegreeBoundedSizeLeaves.frame(N+M)+L+3.

Definition both {k} (p:formula(S k)) b M N L :=
 Nat.max (Nat.max(all_at p true b M N L)(all_at p false b M N L))
         (Nat.max(pick_at p true b M N L)(pick_at p false b M N L)).
Fixpoint prefix (f:nat->nat) m :=
 match m with 0=>f 0 | S j=>Nat.max(prefix f j)(f(S j)) end.
Lemma prefix_member f i m (within:i<=m):f i<=prefix f m.
Proof. induction within;[destruct i;cbn [prefix];[reflexivity|apply Nat.le_max_r]|].
 cbn [prefix];eapply Nat.le_trans;[exact IHwithin|apply Nat.le_max_l]. Qed.
Lemma prefix_bound f m a (all:forall i,i<=m->f i<=a):prefix f m<=a.
Proof. induction m;cbn [prefix];[apply all;lia|apply Nat.max_lub;[apply IHm;intros;apply all;lia|apply all;lia]]. Qed.

Definition W {k} (p:formula(S k)) b M L :=
 prefix(fun m=>prefix(fun N=>both p b m N L)(mag b m))M.
Lemma member {k} (p:formula(S k)) b M N L (fit:N<=mag b M):
 both p b M N L<=W p b M L.
Proof. unfold W;eapply Nat.le_trans;[exact(prefix_member (fun n=>both p b M n L) N (mag b M) fit)|].
 apply(prefix_member (fun m=>prefix(fun n=>both p b m n L)(mag b m)) M M);lia. Qed.

Lemma both_limit {k} (p:formula(S k)) b M N L U (le:L<=U):
 both p b M N L<=both p b M N U.
Proof.
 unfold both,all_at,pick_at,bytes,case_fee.
 apply Nat.max_le_compat;apply Nat.max_le_compat.
 all:repeat lazymatch goal with
 | |- ?x <= ?x => exact (Nat.le_refl x)
 | H : ?l <= ?u |- ?l <= ?u => exact H
 | |- S _ <= S _ => apply le_n_S
 | |- _+_ <= _+_ => apply Nat.add_le_mono
 | |- _*_ <= _*_ => apply Nat.mul_le_mono
 end.
Qed.
Theorem monotone {k} (p:formula(S k)) b M M' L L' (width:M<=M')(limit:L<=L'):
 W p b M L<=W p b M' L'.
Proof.
 unfold W;apply prefix_bound;intros m hm;apply prefix_bound;intros n hn.
 eapply Nat.le_trans;[exact(both_limit p b m n L L' limit)|].
 eapply Nat.le_trans;[exact(prefix_member(fun j=>both p b m j L') n (mag b m) hn)|].
 apply(prefix_member(fun z=>prefix(fun j=>both p b z j L')(mag b z)) m M');lia.
Qed.
Theorem all_rows {k} (p:formula(S k)) sign b v M L (fit:forall i,v i<=M):
 GroundBinderEvaluated.bill p sign b v M L<=W p b M L.
Proof.
 eapply Nat.le_trans;[|apply member,GroundBinderEstimate.magnitude_ok,fit].
 eapply Nat.le_trans with(m:=all_at p sign b M(value v b)L).
 - unfold GroundBinderEvaluated.bill,all_at;apply Nat.add_le_mono_l,bytes_paid,fit.
 - unfold both;destruct sign;eapply Nat.le_trans;[|apply Nat.le_max_l| |apply Nat.le_max_l];
   first[apply Nat.le_max_l|apply Nat.le_max_r].
Qed.
Theorem pick {k} (p:formula(S k)) sign b v M L row (fit:forall i,v i<=M)(small:nodes row<=L):
 GroundBinderPick.node_bound p sign b (value v b)(value v b+M)(GroundBinderValue.witness v b)row<=W p b M L.
Proof.
 eapply Nat.le_trans;[|apply member,GroundBinderEstimate.magnitude_ok,fit].
 eapply Nat.le_trans with(m:=pick_at p sign b M(value v b)L).
 - unfold GroundBinderPick.node_bound,pick_at;pose proof(proj2(proj2(GroundBinderBudget.priced v b M fit)));lia.
 - unfold both;destruct sign;eapply Nat.le_trans;[|apply Nat.le_max_r| |apply Nat.le_max_r];
   first[apply Nat.le_max_l|apply Nat.le_max_r].
Qed.

Lemma largest_bounded k v M (fit:forall i,v i<=M):largest k v<=M.
Proof. revert v fit;induction k;intros v fit;cbn[largest];[lia|apply Nat.max_lub;[apply fit|apply IHk;intro;apply fit]]. Qed.
Corollary all_largest {k} (p:formula(S k)) sign b v M L (fit:forall i,v i<=M):
 GroundBinderEvaluated.bill p sign b v (largest k v) L<=W p b M L.
Proof. eapply Nat.le_trans;[apply all_rows,GroundBinderDecision.largest_ok|apply monotone;[apply largest_bounded,fit|lia]]. Qed.
Corollary pick_largest {k} (p:formula(S k)) sign b v M L row (fit:forall i,v i<=M)(small:nodes row<=L):
 GroundBinderPick.node_bound p sign b (value v b)(value v b+largest k v)(GroundBinderValue.witness v b)row<=W p b M L.
Proof. eapply Nat.le_trans;[apply pick;[apply GroundBinderDecision.largest_ok|exact small]|apply monotone;[apply largest_bounded,fit|lia]]. Qed.
Print Assumptions all_rows.
Print Assumptions pick.
Print Assumptions monotone.
Print Assumptions all_largest.
Print Assumptions pick_largest.
