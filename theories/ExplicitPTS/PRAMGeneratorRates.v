From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetBatch PRAMStencil PRAMStencilScript PRAMWireGrade PRAMStencilBudget RAMStencilGrade.
Import ListNotations.
Ltac closepolys:=
 match goal with
 | |- polynomial (fun k=>@?p k+@?q k)=>apply (poly_add p q);closepolys
 | |- polynomial (fun k=>@?p k*@?q k)=>apply (poly_mul p q);closepolys
 | |- polynomial (fun k=>S(@?p k))=>apply (poly_succ p);closepolys
 | _=>first [assumption|apply poly_const|apply poly_identity]
 end.
Lemma material_rate q:forall K,polynomial K->polynomial(fun k=>material q (K k)).
Proof. induction q;intros K P;cbn [material];try specialize(IHq1 K P);try specialize(IHq2 K P);closepolys. Qed.
Lemma space_rate q K M:polynomial K->polynomial M->polynomial(fun k=>space q (K k) (M k)).
Proof. intros A B;unfold space;pose proof(material_rate q K A);closepolys. Qed.
Lemma row_rate c i b K M:polynomial K->polynomial M->polynomial (fun k=>row_size c i b (K k) (M k)).
Proof. intros A B;unfold row_size;pose proof(space_rate (loop c i b) K M A B);closepolys. Qed.
Theorem effort_rate q:forall K M,polynomial K->polynomial M->polynomial(fun k=>effort q (K k) (M k)).
Proof. induction q;intros K M A B;cbn [effort].
 all: try solve [try pose proof(IHq1 K M A B);try pose proof(IHq2 K M A B);try pose proof(space_rate q1 K M A B);closepolys].
 set (R:=fun k=>row_size count q1 q2 (K k) (M k)).
 assert(P:polynomial R)by (apply row_rate;assumption).
 pose proof(IHq1 K M A B);pose proof(IHq2 K R A P).
 change (polynomial (fun k=>150*(1+R k)+5*K k+copies count*M k+effort q1 (K k) (M k)+
 K k*(305*(1+R k)+K k+effort q2 (K k) (R k))));closepolys.
Qed.
