(** Unshared node counts of the original signed atomic proofs. Every bound
    below is reified in the nonnegative, one-variable polynomial language. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRProofs.
From Pi1Limits Require GroundBinderAtom GroundBinderBudget GroundBinderEstimate
 GroundBinderValue GroundProofAtoms GroundProofArguments GroundProofOriginalOrder
 GroundDegreeObservation GroundDegreeChallenge GroundDegreeCounter
 GroundDegreeBoundedSizeLeaves GroundDegreeObservationSize GroundDegreeTableSize
 GroundProofCostPolynomial.
Import FirstOrder Codes.
Unset Implicit Arguments.

Import GroundProofCostPolynomial.
Definition representation (f:nat->nat) := {p:poly | forall n,run p n=f n}.

(** Reify a literal sum/product expression, treating input-independent
    terms as coefficients. Fixed fourth powers occur in the observer. *)
Local Ltac quote_poly n e :=
 lazymatch e with
 | n => constr:(input)
 | context[n] =>
   lazymatch e with
   | run ?p n => constr:(p)
   | S ?x => let a:=quote_poly n x in constr:(plus (constant 1) a)
   | ?x+?y => let a:=quote_poly n x in let b:=quote_poly n y in constr:(plus a b)
   | ?x*?y => let a:=quote_poly n x in let b:=quote_poly n y in constr:(times a b)
   | ?x^4 => let a:=quote_poly n x in constr:(times a(times a(times a(times a(constant 1)))))
   | ?x^2 => let a:=quote_poly n x in constr:(times a(times a(constant 1)))
   end
 | _ => constr:(constant e)
 end.
Local Ltac quote_goal :=
 lazymatch goal with |- run ?w ?n = ?e =>
 let p:=quote_poly n e in unify w p; reflexivity end.

Definition law : representation GroundDegreeObservationSize.law_budget.
Proof.
 eexists;intro n;unfold GroundDegreeObservationSize.law_budget,
 GroundDegreeObservationSize.enumeration,GroundDegreeObservationSize.split_fee,
 GroundDegreeObservationSize.allowance,GroundDegreeObservationSize.base,GroundDegreeTableSize.budget.
 quote_goal.
Defined.
Definition table : representation GroundDegreeTableSize.budget.
Proof. eexists;intro n;unfold GroundDegreeTableSize.budget;quote_goal. Defined.
Definition leaf : representation GroundBinderEstimate.leaf.
Proof.
 eexists;intro n;unfold GroundBinderEstimate.leaf,GroundDegreeBoundedSizeLeaves.products,
 GroundDegreeBoundedSizeLeaves.sums,GroundDegreeBoundedSizeLeaves.frame,
 GroundDegreeBoundedSizeLeaves.observed,GroundDegreeBoundedSizeLeaves.numerals;quote_goal.
Defined.
Definition magnitude {k}(t:FirstOrder.term k):representation(GroundBinderEstimate.magnitude t).
Proof.
 induction t;try destruct IHt as [p h];try destruct IHt1 as [p h],IHt2 as [q l];
 eexists;intro n;cbn [GroundBinderEstimate.magnitude];unfold GroundBinderEstimate.basic;
 try rewrite <-h;try rewrite <-l;quote_goal.
Defined.
Definition evaluation {k}(t:FirstOrder.term k):representation(GroundBinderEstimate.budget t).
Proof.
 induction t;try destruct IHt as [p h];try destruct IHt1 as [p h],IHt2 as [q l];
 eexists;intro n;cbn [GroundBinderEstimate.budget];
 match goal with |-context[GroundBinderEstimate.leaf (GroundBinderEstimate.magnitude ?s ?z)] =>
   let h := constr:(eq_trans (GroundProofCostPolynomial.substitution (proj1_sig leaf)(proj1_sig(magnitude s)) z)
        (eq_trans (f_equal (run(proj1_sig leaf))(proj2_sig(magnitude s) z))
                  (proj2_sig leaf (GroundBinderEstimate.magnitude s z)))) in rewrite <-h end;
 try rewrite <-h;try rewrite <-l;quote_goal.
Defined.

Definition counter N := nodes Order+nodes Equality+2+2*nodes Codes.zero+
 (N+N)*(1+nodes Codes.successor)+3+nodes top_proof+
 31*S(GroundDegreeTableSize.budget(2+N)+GroundDegreeObservationSize.law_budget(2+N)*nodes Bottom).
Definition compare N := GroundDegreeBoundedSizeLeaves.sums N+
 GroundBinderEstimate.budget (@variable 1 fzero) N + counter N.
Definition comparison : representation compare.
Proof.
 eexists;intro n;unfold compare,counter,GroundDegreeBoundedSizeLeaves.sums,GroundDegreeBoundedSizeLeaves.frame,
 GroundDegreeBoundedSizeLeaves.observed,GroundDegreeBoundedSizeLeaves.numerals.
 rewrite <-(proj2_sig(evaluation (@variable 1 fzero))),<-(proj2_sig table),<-(proj2_sig law).
 change (2+n) with (run (plus (constant 2) input) n);rewrite <-!substitution;quote_goal.
Defined.

Lemma canonical f (rep:representation f) i j (le:i<=j):f i<=f j.
Proof. rewrite <-(proj2_sig rep i),<-(proj2_sig rep j);apply monotone,le. Qed.

Lemma compare_bound order i j N (small:i<=N)(small':j<=N):
 nodes(GroundBinderAtom.comparison order i j)<=compare N.
Proof.
 assert(t:forall q,q<=2+N -> GroundDegreeTableSize.budget q<=GroundDegreeTableSize.budget(2+N))
   by(intros q h;apply(canonical _ table),h).
 assert(l:forall q,q<=2+N -> GroundDegreeObservationSize.law_budget q<=GroundDegreeObservationSize.law_budget(2+N))
   by(intros q h;apply(canonical _ law),h).
 assert(negcost:forall q,q<=2+N ->
  GroundDegreeTableSize.budget q+GroundDegreeObservationSize.law_budget q*nodes Bottom <=
  GroundDegreeTableSize.budget(2+N)+GroundDegreeObservationSize.law_budget(2+N)*nodes Bottom).
 { intros q h;apply Nat.add_le_mono;[apply t|apply Nat.mul_le_mono_r,l];assumption. }
 assert(wires:(i+j)*(1+nodes Codes.successor)<=(N+N)*(1+nodes Codes.successor))
   by(apply Nat.mul_le_mono_r;lia).
 destruct order;unfold GroundBinderAtom.comparison;
 [destruct(i<=?j)|destruct(i=?j)].
 - pose proof(GroundDegreeBoundedSizeLeaves.order_bound i j N small small').
   unfold compare,GroundDegreeBoundedSizeLeaves.sums.
   pose proof(Nat.mul_le_mono_r (S j)(S N)(GroundDegreeBoundedSizeLeaves.frame N) ltac:(lia));lia.
 - pose proof(GroundProofOriginalOrder.size i j)as z;unfold GroundProofOriginalOrder.budget in z.
   specialize(negcost (2+j) ltac:(lia));unfold compare,counter;lia.
 - unfold GroundBinderAtom.reflexive.
   pose proof(GroundBinderBudget.priced (fun _:Fin 1=>i)(variable fzero)N (fun _=>small))as [_ [_ h]].
   unfold compare;lia.
 - unfold GroundDegreeObservation.neq;rewrite GroundDegreeChallenge.same;fold (GroundDegreeCounter.r3 i j).
   pose proof(GroundDegreeCounter.r3_nodes i j)as z;cbv zeta in z.
   specialize(negcost (2+Nat.min i j) ltac:(lia));unfold compare,counter;lia.
Qed.

Definition range {k}(x y:FirstOrder.term k) M :=
 M+(GroundBinderEstimate.magnitude x M+GroundBinderEstimate.magnitude y M).
Definition operators {k}(x y:FirstOrder.term k) :=
 nodes(GroundBinderAtom.op true true x y)+nodes(GroundBinderAtom.op true false x y)+
 nodes(GroundBinderAtom.op false true x y)+nodes(GroundBinderAtom.op false false x y).
Definition budget {k}(x y:FirstOrder.term k) M :=
 let N:=range x y M in
 operators x y + S(S k)*(3*GroundProofArguments.coefficient*(S N)^2+2)+
 GroundBinderEstimate.budget x M + GroundBinderEstimate.budget y M + compare N + 3.

Definition budget_poly {k}(x y:FirstOrder.term k):representation(budget x y).
Proof.
 set(r:=plus input(plus(proj1_sig(magnitude x))(proj1_sig(magnitude y)))).
 assert(runs:forall n,run r n=range x y n).
 { intro n;unfold r,range;cbn [run];rewrite !(proj2_sig (magnitude _));reflexivity. }
 eexists;intro n;unfold budget;rewrite <-runs,
  <-(proj2_sig(evaluation x) n),<-(proj2_sig(evaluation y) n),
  <-(proj2_sig comparison (run r n)),<-substitution.
 quote_goal.
Defined.

Definition bill {k}(x y:FirstOrder.term k):poly:=proj1_sig(budget_poly x y).

Theorem priced {k} order (x y:FirstOrder.term k) v M (fit:forall i,v i<=M):
 nodes(GroundBinderAtom.term order x y v)<=run(bill x y)M.
Proof.
 unfold bill;rewrite (proj2_sig(budget_poly x y) M).
 set(i:=GroundProofAtoms.value v x);set(j:=GroundProofAtoms.value v y).
 set(N:=range x y M);set(bit:=GroundProofAtoms.verdict order i j).
 assert(mx:=GroundBinderEstimate.magnitude_ok v x M fit).
 assert(my:=GroundBinderEstimate.magnitude_ok v y M fit).
 assert(ix:i<=N)by(unfold i,N,range;lia).
 assert(jy:j<=N)by(unfold j,N,range;lia).
 assert(mn:M<=N)by(unfold N,range;lia).
 set(env:=GroundBinderAtom.values i j v).
 assert(envfit:forall a,env a<=N).
 { intro a;dependent elimination a as[fzero|fsucc a];[exact ix|].
   dependent elimination a as[fzero|fsucc a];[exact jy|exact (Nat.le_trans _ _ _ (fit a) mn)]. }
 pose proof(GroundProofArguments.run_size (GroundBinderAtom.op order bit x y)(S(S k))env N envfit).
 pose proof(compare_bound order i j N ix jy).
 destruct(GroundBinderBudget.priced v x M fit)as[_ [_ tx]].
 destruct(GroundBinderBudget.priced v y M fit)as[_ [_ ty]].
 assert(opfit:nodes(GroundBinderAtom.op order bit x y)<=operators x y)
  by(unfold operators;destruct order,bit;lia).
 unfold GroundBinderAtom.term;fold i j bit env;unfold budget;fold N.
 lazymatch goal with |- _ <= ?rhs => change (S(S(S(nodes(GroundProofArguments.run (GroundBinderAtom.op order bit x y)(S(S k))env)+
   nodes(GroundBinderValue.witness v x))+nodes(GroundBinderValue.witness v y))+
   nodes(GroundBinderAtom.comparison order i j))<=rhs) end.
 lia.
Qed.

Theorem increasing {k}(x y:FirstOrder.term k) M N:
 M<=N -> run(bill x y)M<=run(bill x y)N.
Proof. apply monotone. Qed.

Corollary power_bound {k} order (x y:FirstOrder.term k) v M (fit:forall i,v i<=M):
 nodes(GroundBinderAtom.term order x y v)<=run(bill x y)1*(S M)^degree(bill x y).
Proof. eapply Nat.le_trans;[exact(priced order x y v M fit)|apply monomial]. Qed.

Print Assumptions priced.
Print Assumptions increasing.
Print Assumptions power_bound.
