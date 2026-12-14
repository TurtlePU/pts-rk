From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget BlockNames PRAMNames PRAMTables PRAMViews PRAMArrows PRAMScan PRAMProgram PRAMState
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMWords PRAMWordViews PRAMProbeLevels PRAMRangePort PRAMChecks PRAMRetain.
Import ListNotations.

(** The two encoded bases of an equality subproblem occupy ports 265/266.
    Whole physical trees use the shared name table. An immediate rank
    instead uses one literal-word test, guarded by exact length. *)
Definition atomic_inputs q:=
 [atrow q 260 (half (cell 265));atrow q 261 (half (cell 266));atrow q 262 (bsize (cell 265))].
Definition atomic_bit:=let x:=cell 265 in let y:=cell 266 in
 mul (eq (bsize x) (bsize y)) (choose (add (odd x) (odd y))
       (eq (bword x (lit 0)) (bword y (lit 0))) (cell 263)).
Definition atomic q n out:=atomic_inputs q++query q n 263++[atrow q out atomic_bit].
Definition physical (text:list token) (s:store) z t:=
 (exists r,z=2*r+1 /\t=rank r) \/
 (exists a,z=2*a /\s 98 a=ClosedTarget.size t /\a+ClosedTarget.size t<=length text /\
   slice text a (ClosedTarget.size t)=Intervals.prefix t).
Lemma encode_visible w text s addr counts x a:word_bank w text s->
 PRAMLiteral.base_layout text addr counts a->
 (forall p,x<>RecordRequests.known_rank p)->s 98 (addr x)=counts x->
 physical text s (encode addr x) (RecordRequests.fetch a x).
Proof.
 intros Bank L T B;specialize (L x);destruct x as [p|p|r].
 - right;exists (addr (RecordRequests.raw_at p));destruct L as [[I V] K];split;[reflexivity|];rewrite B,K;auto.
 - right;exists (addr (RecordRequests.erased_at p));destruct L as [[I V] K];split;[reflexivity|];rewrite B,K;auto.
 - left;exists r;auto.

Qed.
Lemma root_from_slice text a t:a+ClosedTarget.size t<=length text->slice text a (ClosedTarget.size t)=Intervals.prefix t->
 nth a text (rank_token 0)=nth 0 (Intervals.prefix t) (rank_token 0).
Proof.
 intros B R;rewrite <-R,(nested_read text (rank_token 0) a (ClosedTarget.size t) 0 (MarkedCursor.tree_positive t) B),Nat.add_0_r;reflexivity.
Qed.
Lemma base_local w text s i e t:word_bank w text s->physical text s (value s i e) t->
 value s i (bsize e)=ClosedTarget.size t /\value s i (bword e (lit 0))=token_word (nth 0 (Intervals.prefix t) (rank_token 0)) /\
 (value s i (odd e)=0->value s i (half e)+ClosedTarget.size t<=length text /\slice text (value s i (half e)) (ClosedTarget.size t)=Intervals.prefix t).
Proof.
 intros [T _] [[r [E ->]]|[a [E [L [B V]]]]].
 - assert (O:value s i (odd e)=1) by (apply odd_code with (k:=r);auto).
   destruct (immediate s i e r E) as [Size Word];split;auto;split;[apply (proj1 (Word (lit 0) 0 eq_refl ltac:(cbn;lia)))|rewrite O;discriminate].
 - assert (Z:value s i e=2*a+0) by lia;assert (O:value s i (odd e)=0) by (apply odd_code with (k:=a);auto).
   assert (H:value s i (half e)=a) by (cbn [value];rewrite Z;apply halves_digit;lia).
   unfold bsize,bword;rewrite !choose_value,O;cbn [lit Nat.eqb add value calculate];change (value s i e/2) with (value s i (half e));
   rewrite H,Nat.add_0_r,L,T by (pose proof (MarkedCursor.tree_positive t);lia);rewrite (root_from_slice text a t B V);auto.
Qed.
Lemma root_injective t u:ClosedTarget.size t=1->ClosedTarget.size u=1->
 token_word (nth 0 (Intervals.prefix t) (rank_token 0))=token_word (nth 0 (Intervals.prefix u) (rank_token 0))->t=u.
Proof.
 intros A B C;apply token_word_inj in C;destruct t as [| | |o x y],u as [| | |o' x' y'];cbn [ClosedTarget.size Intervals.prefix nth] in *;try congruence;
 try (pose proof (MarkedCursor.tree_positive x));try (pose proof (MarkedCursor.tree_positive x'));lia.
Qed.
Lemma literal_size s text i e t:physical text s (value s i e) t->value s i (odd e)<>0->ClosedTarget.size t=1.
Proof. intros [[r [E ->]]|[a [E _]]] N;[reflexivity|exfalso;apply N;apply odd_code with (k:=a);auto;lia]. Qed.
Lemma atomic_semantic q n w text s r t u:
 n=length text->r<q->PRAMNames.fits w text->word_bank w text s->
 physical text s (s 265 r) t->physical text s (s 266 r) u->
 0<n ->
 let p:=semantics (atomic_inputs q) s in let v:=semantics (query q n 263) p in
 (value v r atomic_bit=1 <->t=u).
Proof.
 intros -> R F Bank A B Nonempty p v;assert (Len:ClosedTarget.size t<=length text) by (destruct A as [[rank0 [_ ->]]|[addr [_ [_ [L _]]]]];[cbn;lia|lia]).
 assert (Keep:forall k,k<260\/263<k ->k<>235->k<>236->k<>237->forall i,v k i=s k i).
 { intros k K H I J i;unfold v;rewrite query_keep by lia;unfold p,atomic_inputs;cbn [semantics];rewrite !at_other by lia;reflexivity. }
 assert (PKept:forall k,k<260\/262<k ->forall i,p k i=s k i) by
   (intros k K i;unfold p,atomic_inputs;cbn [semantics];rewrite !at_other by lia;reflexivity).
 assert (In1:p 260 r=s 265 r/2 /\p 261 r=s 266 r/2 /\p 262 r=value s r (bsize (cell 265))).
 { unfold p,atomic_inputs;cbn [semantics];rewrite !at_other,!at_self by lia;cbn [cell value];rewrite ?at_other by lia.
   repeat split;repeat rewrite at_other by lia;repeat rewrite at_self by lia;cbn [cell value];repeat rewrite at_other by lia;try reflexivity. }
 destruct In1 as [P [Q S]];pose proof (base_local w text s r (cell 265) t Bank A) as [Size _].
 assert (Ready:word_bank w text p) by (destruct Bank as [Tok Tab];split;intros;rewrite PKept by lia;auto).
 pose proof (query_exact q 263 w text p r R F Ready ltac:(rewrite S,Size;exact Len)) as EQ;
 fold v in EQ;rewrite P,Q,S,Size in EQ.
 assert (Inputs:word_bank w text v) by (destruct Bank as [Tok Tab];split;intros;rewrite Keep by lia;auto).
 assert (Physical:forall q t,physical text s (s q r) t->(q=265\/q=266)->physical text v (value v r (cell q)) t).
 { intros q0 t0 H Q0;cbn [cell value];rewrite Keep by lia;destruct H as [I|[a [E [L Rest]]]];[left;exact I|right;exists a;rewrite Keep by lia;auto]. }
 pose proof (Physical 265 t A ltac:(auto)) as X;pose proof (Physical 266 u B ltac:(auto)) as Y.
 destruct (base_local w text v r (cell 265) t Inputs X) as [SX [WX IX]];
 destruct (base_local w text v r (cell 266) u Inputs Y) as [SY [WY IY]].
 unfold atomic_bit;cbn [mul eq value calculate];rewrite SX,SY,choose_value;cbn [eq add value calculate];rewrite WX,WY;
 change (value v r (cell 263)) with (v 263 r);rewrite EQ.
 destruct (Nat.eqb_spec (ClosedTarget.size t) (ClosedTarget.size u)) as [Equal|Different];cbn [Nat.b2n Nat.mul];[rewrite Nat.add_0_r|intuition congruence].
 destruct (Nat.eqb_spec (value v r (odd (cell 265))+value v r (odd (cell 266))) 0) as [Reg|Imm].
 - assert (O:value v r (odd (cell 265))=0 /\value v r (odd (cell 266))=0) by lia.
   destruct (IX (proj1 O)) as [V1 V2];destruct (IY (proj2 O)) as [U1 U2];
   cbn [cell value] in V1,V2,U1,U2;rewrite Keep in V1,V2,U1,U2 by lia.
   unfold same_range;destruct (ClosedTarget.size t) eqn:N;[pose proof (MarkedCursor.tree_positive t);lia|].
   assert (One:forall b,Nat.b2n b=1<->b=true) by (intros [];intuition discriminate).
   rewrite One,range_query_correct by (auto || lia);rewrite <-Equal in U2;rewrite V2,U2;split;[apply prefix_inj|now intros ->].
 - assert (Unit:ClosedTarget.size t=1 /\ClosedTarget.size u=1).
   { destruct (Nat.eq_dec (value v r (odd (cell 265))) 0) as [Z|Z].
     - assert (U:ClosedTarget.size u=1) by (apply (literal_size v text r (cell 266) u Y);lia);lia.
     - assert (U:ClosedTarget.size t=1) by (apply (literal_size v text r (cell 265) t X);lia);lia. }
   destruct (Nat.eqb_spec (token_word (nth 0 (Intervals.prefix t) (rank_token 0))) (token_word (nth 0 (Intervals.prefix u) (rank_token 0)))) as [C|C];
   cbn [Nat.b2n];[split;auto;intros;eapply root_injective;tauto|split;[discriminate|intros ->;congruence]].
Qed.
