From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMRangePort PRAMProbeLevels.
Import ListNotations.

Definition binary n:=n=0\/n=1.
Lemma binary_bool b:binary (Nat.b2n b).
Proof. destruct b;unfold binary;cbn;auto. Qed.
Lemma binary_mul a b:binary a->binary b->binary (a*b).
Proof. intros [A|A] [B|B];subst a;subst b;unfold binary;auto. Qed.
Lemma query_binary q n out s r:r<q->binary (semantics (query q n out) s out r).
Proof. intro R;unfold query;cbn [semantics];rewrite semantics_cat;cbn [semantics];rewrite at_self by exact R;
 unfold range_bit;rewrite choose_value;destruct (_=?0);[right;reflexivity|];unfold eq_ranges;cbn [mul eq value calculate];apply binary_mul;apply binary_bool. Qed.
Lemma atomic_kept q n out s p:(p<235\/237<p<260\/263<p)->p<>out->forall j,semantics (atomic q n out) s p j=s p j.
Proof. intros P D j;unfold atomic;rewrite !semantics_cat;cbn [semantics];rewrite at_other,query_keep by lia;unfold atomic_inputs;cbn [semantics];now rewrite !at_other by lia. Qed.
Lemma atomic_bin q n out s r:r<q->binary (semantics (atomic q n out) s out r).
Proof. intro R;unfold atomic;rewrite !semantics_cat;cbn [semantics];rewrite at_self by exact R;
 unfold atomic_bit;cbn [mul eq value calculate];apply binary_mul;[apply binary_bool|rewrite choose_value;destruct (_=?0)];[apply query_binary,R|cbn [eq value calculate];apply binary_bool]. Qed.
Lemma atomic_correct q w text out s r t u:r<q->0<length text->fits w text->word_bank w text s->
 physical text s (s 265 r) t->physical text s (s 266 r) u->
 (semantics (atomic q (length text) out) s out r=1 <->t=u).
Proof. intros R Len F I A B;unfold atomic;rewrite !semantics_cat;cbn [semantics];rewrite at_self by exact R;
 apply (atomic_semantic q _ w text s r t u eq_refl R F I A B Len). Qed.
Lemma physical_trans text s z code t:(forall j,z 98 j=s 98 j)->physical text s code t->physical text z code t.
Proof. intros K [I|[a [C [W G]]]];[left;exact I|right;exists a;rewrite K;auto]. Qed.
Lemma bank_trans w text s z:(forall p,p=96\/p=304->forall j,z p j=s p j)->word_bank w text s->word_bank w text z.
Proof. intros H [R W];split;intros;rewrite H by auto;auto. Qed.
