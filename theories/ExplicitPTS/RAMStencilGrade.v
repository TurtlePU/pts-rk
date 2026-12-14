From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetALU NetVector PRAMScan PRAMSourceTape PRAMStencil.
Import ListNotations.

(** A narrow field bounds the represented natural; a wide field bounds its
    bit length. Growing an exponential word requires a narrow exponent. *)
Definition combine (op:bool->bool->bool) (x y:option bool):=
 match x,y with Some a,Some b=>Some(op a b)|_,_=>None end.
Fixpoint grade (flags:list bool) (x:scalar):option bool:=match x with
 |constant _=>Some true|input i=>Some(nth i flags true)
 |succ x|root x|halve x=>grade flags x
 |plus x y|times x y=>combine andb (grade flags x) (grade flags y)
 |minus x y=>combine (fun a _=>a) (grade flags x) (grade flags y)
 |depth x=>option_map (fun _=>true) (grade flags x)
 |power x=>match grade flags x with Some true=>Some false|_=>None end end.
Definition legal (o:option bool):=match o with Some _=>true|_=>false end.
Definition small (o:option bool):=match o with Some true=>true|_=>false end.
Fixpoint graded (flags:list bool) q:=match q with
 |fixed _|slot _=>true|word x=>legal (grade flags x)|unary x=>small(grade flags x)
 |pair a b|join a b=>graded flags a&&graded flags b
 |loop count seed body=>small (grade flags count)&&graded flags seed&&graded (true::flags) body
 |zero_case x a b=>legal (grade flags x)&&graded flags a&&graded flags b end.

Definition measured (narrow:bool) k x:=x<2^k /\(narrow=true->x<=k).
Definition fields flags k (f:list nat):=forall i,measured (nth i flags true) k (nth i f 0).
Definition polynomial (f:nat->nat):=exists c d,forall k,f k<=c*(S k)^d.
Fixpoint bound s k:=match s with
 |constant n=>S n|input _=>S k|succ x|root x|halve x|depth x|power x=>S (bound x k)
 |plus x y|minus x y|times x y=>(2+bound x k)*(2+bound y k) end.
Lemma pow_mono i j:i<=j->2^i<=2^j.
Proof. intro I;apply Nat.pow_le_mono_r;lia. Qed.
Lemma natural_word k:k<2^k.
Proof. induction k;cbn [Nat.pow];lia. Qed.
Lemma narrow_result k v:v<=k->measured true k v.
Proof. unfold measured;pose proof(natural_word k);lia. Qed.
Lemma widen flag a b v:a<=b->measured flag a v->measured flag b v.
Proof. intros L [A B];pose proof(pow_mono _ _ L);unfold measured;intuition lia. Qed.
Lemma binary_range a b x y:x<2^a->y<2^b->
 x*y<2^((2+a)*(2+b)) /\ x+y<2^((2+a)*(2+b)).
Proof.
 intros X Y;pose proof(Nat.pow_nonzero 2 a ltac:(lia));pose proof(Nat.pow_nonzero 2 b ltac:(lia)).
 assert(P:2^(S(a+b))<=2^((2+a)*(2+b))) by (apply pow_mono;nia).
 rewrite Nat.pow_succ_r',Nat.pow_add_r in P;nia.
Qed.
Lemma sound s flags g:grade flags s=Some g->forall k f,fields flags k f->measured g (bound s k) (read f s).
Proof.
 revert g;induction s;cbn [grade bound read];intros g G k f F.
 - inversion G;apply narrow_result;lia.
 - inversion G;eapply widen;[|apply F];lia.
 - specialize(IHs _ G k f F).
   destruct IHs as [V M];unfold measured;rewrite Nat.pow_succ_r';intuition lia.
 - destruct(grade flags s1) as [a|] eqn:A;destruct(grade flags s2) as [b|] eqn:B;
   cbn [combine] in G;inversion G;subst g.
   specialize(IHs1 _ eq_refl k f F);specialize(IHs2 _ eq_refl k f F).
   destruct IHs1 as [P Q],IHs2 as [R T];split;[exact (proj2(binary_range _ _ _ _ P R))|].
   destruct a,b;cbn;intros;try discriminate;specialize(Q eq_refl);specialize(T eq_refl);nia.
 - destruct(grade flags s1) as [a|] eqn:A;destruct(grade flags s2) as [b|] eqn:B;
   cbn [combine] in G;inversion G;subst g.
   specialize(IHs1 _ eq_refl k f F);destruct IHs1 as [P Q].
   pose proof(pow_mono (bound s1 k) ((2+bound s1 k)*(2+bound s2 k)) ltac:(nia));unfold measured;intuition nia.
 - destruct(grade flags s1) as [a|] eqn:A;destruct(grade flags s2) as [b|] eqn:B;
   cbn [combine] in G;inversion G;subst g.
   specialize(IHs1 _ eq_refl k f F);specialize(IHs2 _ eq_refl k f F).
   destruct IHs1 as [P Q],IHs2 as [R T];split;[exact (proj1(binary_range _ _ _ _ P R))|].
   destruct a,b;cbn;intros;try discriminate;specialize(Q eq_refl);specialize(T eq_refl);nia.
 - specialize(IHs _ G k f F);destruct IHs as [P Q];pose proof(Nat.div_mod (read f s) 2 ltac:(lia)).
   unfold measured;rewrite Nat.pow_succ_r';intuition nia.
 - specialize(IHs _ G k f F);destruct IHs as [P Q];pose proof(Nat.sqrt_spec (read f s));unfold measured;rewrite Nat.pow_succ_r';intuition nia.
 - destruct(grade flags s) as [a|] eqn:A;inversion G;subst g;specialize(IHs _ eq_refl k f F).
   destruct IHs as [P Q];apply narrow_result;unfold scan_depth.
   pose proof(Nat.log2_le_mono _ _ (Nat.lt_le_incl _ _ P));rewrite Nat.log2_pow2 in H by lia;lia.
 - destruct(grade flags s) as [[|]|] eqn:A;inversion G;subst g;specialize(IHs _ eq_refl k f F).
   destruct IHs as [P Q];specialize(Q eq_refl);pose proof(pow_mono _ _ Q);unfold measured;rewrite Nat.pow_succ_r';intuition lia.
Qed.
Lemma poly_const n:polynomial (fun _=>n).
Proof. exists n,0;intros;cbn [Nat.pow];lia. Qed.
Lemma poly_identity:polynomial (fun k=>k).
Proof. exists 1,1;intros;cbn [Nat.pow];lia. Qed.
Lemma poly_add p q:polynomial p->polynomial q->polynomial(fun k=>p k+q k).
Proof.
 intros [a [b P]] [c [d Q]];exists (a+c),(b+d);intro k;specialize(P k);specialize(Q k).
 assert ((S k)^b<=(S k)^(b+d)) by (apply Nat.pow_le_mono_r;lia).
 assert ((S k)^d<=(S k)^(b+d)) by (apply Nat.pow_le_mono_r;lia);nia.
Qed.
Lemma poly_mul p q:polynomial p->polynomial q->polynomial(fun k=>p k*q k).
Proof.
 intros [a [b P]] [c [d Q]];exists (a*c),(b+d);intro k;rewrite Nat.pow_add_r;specialize(P k);specialize(Q k);nia.
Qed.
Lemma poly_succ p:polynomial p->polynomial(fun k=>S(p k)).
Proof. apply(poly_add (fun _=>1) p),poly_const. Qed.
Lemma poly_comp p q:polynomial p->polynomial q->polynomial(fun k=>p(q k)).
Proof.
 intros [a [b P]] Q;destruct(poly_succ _ Q) as [c [d H]];exists (a*c^b),(d*b);intro k.
 specialize(P(q k));specialize(H k);apply (Nat.pow_le_mono_l _ _ b) in H;
 rewrite Nat.pow_mul_l,<-Nat.pow_mul_r in H;nia.
Qed.
Lemma bound_poly s:polynomial(bound s).
Proof.
 induction s;cbn [bound].
 all: first [apply poly_const|exact (poly_succ _ poly_identity)|apply poly_succ;assumption|
   apply poly_mul; apply (poly_add (fun _=>2)); first [apply poly_const|assumption]| match goal with |- ?G=>idtac G end].
Qed.
Lemma field_mono flags f a b:a<=b->fields flags a f->fields flags b f.
Proof. intros M F i;apply (widen _ a);auto. Qed.
Lemma push flags f k j:fields flags k f->j<=k->fields (true::flags) k (j::f).
Proof. intros F J [|i];cbn [nth];[now apply narrow_result|apply F]. Qed.
