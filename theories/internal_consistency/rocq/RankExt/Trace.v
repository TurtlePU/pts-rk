(** Concrete arithmetic witnesses for the quotient table comparison. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language GroundLogic Certificates FiniteTable RowProof.
From RankWitness Require StandardBits.
From RankExt Require Import Prefix Bits.
Import FirstOrder FunctionalSyntax.
Definition column (s:bool):=if s then 23 else 21.
Definition payload (s:bool):=if s then 24 else 22.
Definition arg (s:bool):=if s then 17 else 16.
Definition prefix a i:=Nat.shiftr a i.
Lemma recurrence a i:prefix a i=prefix a (S i)+prefix a (S i)+(if Nat.testbit a i then 1 else 0).
Proof.
 pose proof(Nat.div2_odd (prefix a i))as step.
 assert(div:Nat.div2(prefix a i)=prefix a(S i)).
 { unfold prefix;rewrite Nat.div2_spec, Nat.shiftr_shiftr. now rewrite Nat.add_1_r. }
 rewrite div in step. rewrite Nat.testbit_odd;unfold prefix in *;destruct(Nat.odd(Nat.shiftr a i));cbn in step;lia.
Qed.
Lemma within_code a i:prefix a i<=a.
Proof. unfold prefix;rewrite Nat.shiftr_div_pow2;apply Nat.div_le_upper_bound;[apply Nat.pow_nonzero;lia|].
 pose proof(Nat.pow_nonzero 2 i ltac:(lia));nia. Qed.
Definition represented v s := represents v (column s)(payload s)(v 25)(prefix(v(arg s))).
Lemma shift_rep v s j k (ok:j=0 \/ j=26 \/ j=27) (rep:represented v s):represented(set v j k)s.
Proof. destruct ok as [E | [E | E]];subst j;destruct s;exact rep. Qed.
Lemma row_yes v s i x (I:fixed 10 i)(X:fixed 10 x)(rep:represented v s)
 (ic:value v i<=v 25)(xc:value v x<=v 25)(right:value v x=prefix(v(arg s))(value v i)):
 proves v(entry s i x).
Proof. destruct s;apply yes;try discriminate;try assumption;apply rep;assumption. Qed.
Lemma row_no v s i x (I:fixed 10 i)(X:fixed 10 x)(rep:represented v s)
 (ic:value v i<=v 25)(xc:value v x<=v 25)(wrong:value v x<>prefix(v(arg s))(value v i)):
 rejects v(entry s i x).
Proof. destruct s;apply no;try discriminate;try assumption;intro present;apply wrong,rep;assumption. Qed.
Lemma has_bit v s (hit:Nat.testbit(v(arg s))(v 0)=true):proves v(parity s).
Proof. intros n G;rewrite parity_raw;destruct s;apply StandardBits.bit_ground,hit. Qed.
Lemma lacks_bit v s (miss:Nat.testbit(v(arg s))(v 0)=false):rejects v(parity s).
Proof. intros n G;change(derives G(neg(fm(names v)(parity s))));rewrite parity_raw;destruct s;
 apply absent;unfold FiniteCodes.member;cbn [arg] in miss;congruence. Qed.
Lemma transition_at v s (rep:represented v s)(ic:v 0<=v 25)(ac:v(arg s)<=v 25)
 (correct:v 27=prefix(v(arg s))(S(v 0))):proves v(transition s).
Proof.
 pose proof(recurrence(v(arg s))(v 0))as rec;rewrite <-correct in rec.
 pose proof(within_code(v(arg s))(v 0))as fit.
 destruct(Nat.testbit(v(arg s))(v 0))eqn:B.
 - apply both;[apply consequent|apply vacuous,entails_not_not,has_bit,B].
   apply both;[apply le_yes;change (S(v 27+v 27)<=v 25);lia|].
   apply row_yes;try stable;try assumption;[change(S(v 27+v 27)<=v 25)|change(S(v 27+v 27)=prefix(v(arg s))(v 0))];lia.
 - apply both;[apply vacuous,lacks_bit,B|apply consequent].
   apply both;[apply le_yes;change (v 27+v 27<=v 25);lia|].
   apply row_yes;try stable;try assumption;[change(v 27+v 27<=v 25)|change(v 27+v 27=prefix(v(arg s))(v 0))];lia.
Qed.
Lemma produces v s (ac:v(arg s)<=v 25)(rep:represented v s):proves v(trace s).
Proof.
 apply both.
 - apply row_yes;try stable;try assumption;try apply Nat.le_refl;try apply Nat.le_0_l.
   change(0=prefix(v(arg s))(v 25));unfold prefix;rewrite Nat.shiftr_div_pow2;apply eq_sym,Nat.div_small.
   pose proof(Nat.pow_gt_lin_r 2(v 25) ltac:(lia));lia.
 - apply both.
   + apply bounded_intro;[discriminate|intros x X].
     destruct(Nat.eq_dec x(v(arg s)))as[->|apart].
     * apply consequent,eq_yes;destruct s;reflexivity.
     * apply vacuous,row_no;try stable;try exact X;try apply Nat.le_0_l;
       [apply shift_rep;[auto|exact rep]|]. destruct s;exact apart.
   + apply bounded_intro;[discriminate|intros i I]. destruct(Nat.eq_dec i(v 25))as[->|apart].
     * apply vacuous,entails_not_not,eq_yes;reflexivity.
     * apply consequent,bounded_intro;[discriminate|intros x X].
       pose(w:=set(set v 0 i)27 x).
       assert(R:represented w s)by(apply shift_rep;[auto|apply shift_rep;[auto|exact rep]]).
       destruct(Nat.eq_dec x(prefix(v(arg s))(S i)))as[correct|wrong].
       -- apply consequent,transition_at;[exact R|exact I|destruct s;exact ac|destruct s;exact correct].
       -- apply vacuous,row_no;try stable;[exact R|change(S i<=v 25);lia|exact X|destruct s;exact wrong].
Qed.
Definition exists_trace s:=Ex(column s)(Ex(payload s)(trace s)).
Theorem allocate v s (ac:v(arg s)<=v 25):proves v(exists_trace s).
Proof.
 destruct(encode (v 25)(v 25)(prefix(v(arg s)))(fun i _=>Nat.le_trans _ _ _ (within_code _ _)ac))as[c [b rep]].
 apply(put _ _ _ c),(put _ _ _ b),produces;destruct s;assumption.
Qed.
Print Assumptions allocate.
