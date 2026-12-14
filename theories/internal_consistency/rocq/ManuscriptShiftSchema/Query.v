From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticAdditionCancellation
 ArithmeticModelCarrier ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticArgumentPruning.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftSchema Require Schema.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation row W R := (fact R(Succ W)).
Definition vector d C s T d' C' s' T' k a t m u l i:=nth i[d;C;s;T;d';C';s';T';k;a;t;m;u;l]Zero.

Lemma labels G W R p d C s T
 (tr:derives G(row W R Tree[p;tj d C s T])):
 (le G d W * le G C W * le G s W * le G T W)%type.
Proof.
 assert(bound:le G(tj d C s T)W)by exact(Payment.within _ _ _ _ _ 1 tr).
 unfold tj,unary in bound.
 pose(left:=fun x y=>ArithmeticCallBounds.forget_successor G _ _(ArithmeticPairDeductions.left_bound G x y)).
 pose(right:=fun x y=>ArithmeticCallBounds.forget_successor G _ _(ArithmeticPairDeductions.right_bound G x y)).
 pose(b0:=transitive _ _ _ _ (right _(pair_term d(pair_term C(pair_term s T))))bound).
 pose(b1:=transitive _ _ _ _ (right d(pair_term C(pair_term s T)))b0).
 pose(b2:=transitive _ _ _ _ (right C(pair_term s T))b1).
 repeat split;first[exact(transitive _ _ _ _ (left d _)b0)|exact(transitive _ _ _ _ (left C _)b1)|
 exact(transitive _ _ _ _ (left s T)b2)|exact(transitive _ _ _ _ (right s T)b2)].
Qed.

Theorem fit G e c p d C s T d' C' s' T' k a t m u l
 (inc:le G(e 1)(e 5))
 (old:derives G(row(e 1)(e 2)Tree[c;tj d C s T]))
 (new:derives G(row(e 5)(e 6)Tree[p;tj d' C' s' T']))
 (left:derives G(Schema.tag e true c t m))(right:derives G(Schema.tag e false p u l))
 (kc:le G(Add k c)(e 5))(amount:le G a(e 5)):
 Schema.fits G e(vector d C s T d' C' s' T' k a t m u l).
Proof.
 destruct(labels _ _ _ _ _ _ _ _ old)as [[[od oc]os]ot].
 destruct(labels _ _ _ _ _ _ _ _ new)as [[[nd nc]ns]nt].
 pose(Q:=Space.numeric G(e 1)(e 5)). pose(W:=transitive _ _ _ _ inc Q).
 pose(B:=Space.original G(e 1)(e 5)). pose(N:=Space.target G(e 1)(e 5)).
 pose(cut:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G k c)kc).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]] idx;try lia;unfold vector;cbn[nth].
 all:first[solve[eapply transitive;[eassumption|exact W]]|solve[eapply transitive;[eassumption|exact Q]]|
  exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 left)B)|
  exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 left)B)|
  exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 right)N)|
  exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 right)N)].
Qed.

Theorem at_child G e c p d C s T d' C' s' T' k a t m u l
 (known:derives G(ManuscriptPassRounds.RoundLogic.call Schema.K[c;tj d C s T;p;tj d' C' s' T']e))
 (inc:le G(e 1)(e 5))
 (old:derives G(row(e 1)(e 2)Tree[c;tj d C s T]))
 (new:derives G(row(e 5)(e 6)Tree[p;tj d' C' s' T']))
 (left:derives G(Schema.tag e true c t m))(right:derives G(Schema.tag e false p u l))
 (image:derives G(Schema.edge e k a s s'))(kc:le G(Add k c)(e 5))(amount:le G a(e 5)):
 derives G(Schema.edge e k a t u).
Proof.
 eapply(Schema.get G e _ _ _ _ (vector d C s T d' C' s' T' k a t m u l) known).
 - exact(fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inc old new left right kc amount).
 - repeat first[exact left|exact right|exact image|exact kc|exact amount|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions at_child.
