(** Instrumented parsing of the existing finite alphabet. The arithmetic
    operations on numerical labels use Runtime's word-operation convention;
    their magnitudes are bounded separately. No typing search is performed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia PArith.Pnat NArith.NArith NArith.Nnat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  ExplicitRuleCodes CertificateMass ExplicitSourceSize.
Import ListNotations.

Module ExplicitDecoderExecution.
Import ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes
  CertificateMass.CertificateMass ExplicitSourceSize.ExplicitSourceSize.

Definition ret {A}(a:A):option A*nat:=(Some a,1).
Definition fail {A}:option A*nat:=(None,1).
Definition bind_run {A B}(r:option A*nat)(f:A->option B*nat):option B*nat:=
  match fst r with
  | None=>(None,1+snd r)
  | Some a=>let q:=f a in(fst q,1+snd r+snd q)
  end.
Definition add_cost {A} c(r:A*nat):= (fst r,c+snd r).
Notation "x <~ a ;; b" := (bind_run a (fun x=>b))
  (at level 100,a at next level,right associativity).

Lemma bind_value A B(r:option A*nat)(f:A->option B*nat):
  fst(bind_run r f)=bind(fst r)(fun x=>fst(f x)).
Proof. destruct r as[[a|]c];reflexivity. Qed.
Lemma bind_agrees A B(r:option A*nat)(f:A->option B*nat)x g:
  fst r=x->(forall a,fst(f a)=g a)->fst(bind_run r f)=bind x g.
Proof. intros<-H;destruct r as[[a|]c];cbn [bind_run bind fst snd];auto. Qed.
Lemma bind_work A B(r:option A*nat)(f:A->option B*nat)R F:
  snd r<=R->(forall a,fst r=Some a->snd(f a)<=F)->snd(bind_run r f)<=1+R+F.
Proof. intros HR HF;destruct r as[[a|]c];cbn [bind_run fst snd] in *;[specialize(HF a eq_refl)|];lia. Qed.

Fixpoint positive_run c:option nat*nat:=
  match c with
  | Atom POne=>ret 1
  | Pair(Atom PEven)c=>x <~ positive_run c ;; (Some(2*x),2)
  | Pair(Atom POdd)c=>x <~ positive_run c ;; (Some(2*x+1),3)
  | _=>fail
  end.
Definition nat_run c:=match c with Atom NZero=>ret 0|_=>positive_run c end.
Theorem positive_value c:fst(positive_run c)=option_map Pos.to_nat(decode_positive c).
Proof.
  induction c as[t|a IHa b IHb];[destruct t;reflexivity|].
  destruct a as[t|a a'];[|reflexivity];destruct t;try reflexivity;
    cbn [positive_run decode_positive];rewrite bind_value,IHb;destruct(decode_positive b)as[p|];
    cbn [decode_positive bind option_map fst];rewrite ?Pos2Nat.inj_xO,?Pos2Nat.inj_xI;f_equal;lia.
Qed.
Theorem nat_value c:fst(nat_run c)=decode_nat c.
Proof.
  destruct c as[t|a b];[destruct t;try reflexivity|];
    change(fst(positive_run(Pair a b))=option_map Pos.to_nat(decode_positive(Pair a b)));
    apply positive_value.
Qed.
Theorem positive_work c:snd(positive_run c)<=6*code_size c.
Proof.
  induction c as[t|a IHa b IHb];[destruct t;cbn [positive_run ret fail snd code_size];lia|].
  destruct a as[t|a a'];[|cbn [positive_run fail snd code_size];lia];destruct t;
    cbn [positive_run fail snd code_size];try lia.
  all: eapply Nat.le_trans;[apply bind_work;[exact IHb|intros;cbn [snd];reflexivity]|lia].
Qed.
Theorem nat_work c:snd(nat_run c)<=6*code_size c.
Proof.
  destruct c as[t|a b];[destruct t;try apply positive_work;cbn [nat_run ret snd code_size];lia|apply positive_work].
Qed.
Theorem positive_bound c:forall x,fst(positive_run c)=Some x->x<=2^(code_size c).
Proof.
  induction c as[t|a IHa b IHb];intros x H;[destruct t;inversion H;cbn [code_size Nat.pow];lia|].
  destruct a as[t|a a'];[|discriminate];destruct t;try discriminate;
    cbn [positive_run] in H;rewrite bind_value in H;
    destruct(fst(positive_run b))as[y|]eqn:E;cbn [bind fst] in H;try discriminate;
    inversion H;subst x;specialize(IHb y eq_refl);
    assert(HP:1<=2^(code_size b))by(rewrite <- (Nat.pow_1_l(code_size b)) at 1;apply Nat.pow_le_mono_l;lia);
    cbn [code_size];
    rewrite !Nat.pow_succ_r';nia.
Qed.
Theorem nat_bound c x:fst(nat_run c)=Some x->x<=2^(code_size c).
Proof.
  destruct c as[t|a b];[destruct t;try apply positive_bound;cbn [nat_run ret fst];intro H;inversion H;lia|apply positive_bound].
Qed.

Fixpoint fin_run n k:option(Fin n)*nat:=
  match n return option(Fin n)*nat with
  | 0=>fail
  | S n=>match k with 0=>ret fzero|S k=>i <~ fin_run n k ;; ret(fsucc i)end
  end.
Theorem fin_value n:forall k,fst(fin_run n k)=decode_fin n k.
Proof.
  induction n;intros k;[reflexivity|];destruct k;[reflexivity|].
  cbn [fin_run decode_fin];rewrite bind_value,IHn;destruct(decode_fin n k);reflexivity.
Qed.
Theorem fin_work n:forall k,snd(fin_run n k)<=3*(S n).
Proof.
  induction n;intros k;[cbn [fin_run fail snd];lia|];destruct k;[cbn [fin_run ret snd];lia|].
  cbn [fin_run];eapply Nat.le_trans;[apply bind_work;[apply IHn|intros;cbn [ret snd];reflexivity]|lia].
Qed.

Fixpoint term_run c n:option(Term nat n)*nat:=
  match c with
  | Pair(Atom TSort)r=>r <~ nat_run r ;; ret(𝓤 r)
  | Pair(Atom TVar)i=>k <~ nat_run i ;; i <~ fin_run n k ;; ret(var i)
  | Pair(Atom TPi)(Pair A B)=>A <~ term_run A n ;; B <~ term_run B(S n) ;; ret(Π A B)
  | Pair(Atom TLam)(Pair A b)=>A <~ term_run A n ;; b <~ term_run b(S n) ;; ret(lam A b)
  | Pair(Atom TApp)(Pair f u)=>f <~ term_run f n ;; u <~ term_run u n ;; ret(app f u)
  | _=>fail
  end.
Theorem term_value:forall c n,fst(term_run c n)=decode_term c n.
Proof.
  fix IH 1;intros c n;destruct c as[t|a b];[reflexivity|].
  destruct a as[t|a a'];[|reflexivity];destruct t;try reflexivity.
  - cbn [term_run decode_term];apply bind_agrees;[apply nat_value|intro;reflexivity].
  - cbn [term_run decode_term];apply bind_agrees;[apply nat_value|intro].
    apply bind_agrees;[apply fin_value|intro;reflexivity].
  - destruct b;[reflexivity|];cbn [term_run decode_term];apply bind_agrees;[apply IH|intro];
      apply bind_agrees;[apply IH|intro;reflexivity].
  - destruct b;[reflexivity|];cbn [term_run decode_term];apply bind_agrees;[apply IH|intro];
      apply bind_agrees;[apply IH|intro;reflexivity].
  - destruct b;[reflexivity|];cbn [term_run decode_term];apply bind_agrees;[apply IH|intro];
      apply bind_agrees;[apply IH|intro;reflexivity].
Qed.
Theorem term_work:forall c n,snd(term_run c n)<=32*(n+code_size c+1)*code_size c.
Proof.
  fix IH 1;intros c n;destruct c as[t|a b];[cbn [term_run fail snd code_size];lia|].
  destruct a as[t|a a'];[|cbn [term_run fail snd code_size];nia];destruct t;
    try solve[cbn [term_run fail snd code_size];nia].
  - cbn [term_run];eapply Nat.le_trans;[apply bind_work;[apply nat_work|intros;cbn [ret snd];reflexivity]|cbn [code_size];nia].
  - cbn [term_run];eapply Nat.le_trans;[apply bind_work;[apply nat_work|intros;apply bind_work;[apply fin_work|intros;cbn [ret snd];reflexivity]]|cbn [code_size];nia].
  - destruct b as[t|a b];[cbn [term_run fail snd code_size];nia|].
    cbn [term_run];eapply Nat.le_trans;[apply bind_work;[apply IH|intros;apply bind_work;[apply IH|intros;cbn [ret snd];reflexivity]]|cbn [code_size];nia].
  - destruct b as[t|a b];[cbn [term_run fail snd code_size];nia|].
    cbn [term_run];eapply Nat.le_trans;[apply bind_work;[apply IH|intros;apply bind_work;[apply IH|intros;cbn [ret snd];reflexivity]]|cbn [code_size];nia].
  - destruct b as[t|a b];[cbn [term_run fail snd code_size];nia|].
    cbn [term_run];eapply Nat.le_trans;[apply bind_work;[apply IH|intros;apply bind_work;[apply IH|intros;cbn [ret snd];reflexivity]]|cbn [code_size];nia].
Qed.

Fixpoint context_run c n:option(Ctx nat n)*nat:=
  match c with
  | Atom GEmpty=>match n with 0=>ret ε|S _=>fail end
  | Pair(Atom GExtend)(Pair g A)=>match n with
      0=>fail|S n=>g <~ context_run g n ;; A <~ term_run A n ;; ret(g&A)end
  | _=>fail
  end.
Theorem context_value:forall c n,fst(context_run c n)=decode_ctx c n.
Proof.
  fix IH 1;intros c n;destruct c as[t|a b];[destruct t;try reflexivity;destruct n;reflexivity|].
  destruct a as[t|a a'];[|reflexivity];destruct t;try reflexivity.
  destruct b;[reflexivity|];destruct n;[reflexivity|];cbn [context_run decode_ctx];
    apply bind_agrees;[apply IH|intro];apply bind_agrees;[apply term_value|intro;reflexivity].
Qed.
Lemma context_encoded_scope n(G:Ctx nat n):n<=code_size(encode_ctx G).
Proof. induction G;cbn [encode_ctx empty_code extend_code code_size];lia. Qed.
Theorem context_scope c n G:fst(context_run c n)=Some G->n<=code_size c.
Proof.
  rewrite context_value;intro H;rewrite <- (ctx_decode_encode c n G H);apply context_encoded_scope.
Qed.
Theorem context_work:forall c n,snd(context_run c n)<=64*(code_size c+1)^3.
Proof.
  fix IH 1;intros c n;destruct c as[t|a b].
  - destruct t;try destruct n;cbn [context_run fail ret snd code_size Nat.pow];lia.
  - destruct a as[t|a a'];[|cbn [context_run fail snd code_size Nat.pow];nia].
    destruct t;try solve[cbn [context_run fail snd code_size Nat.pow];nia].
    destruct b as[t|g A];[cbn [context_run fail snd code_size Nat.pow];nia|].
    destruct n;[cbn [context_run fail snd code_size Nat.pow];nia|].
    cbn [context_run];eapply Nat.le_trans;[apply bind_work;[apply IH|]|].
    + intros G HG;pose proof(context_scope g n G HG)as Hn.
      apply bind_work with(R:=32*(code_size g+code_size A+1)*code_size A).
      * eapply Nat.le_trans;[apply term_work|nia].
      * intros;cbn [ret snd];reflexivity.
    + cbn [code_size Nat.pow];nia.
Qed.

Fixpoint list_run c:option(list code)*nat:=
  match c with Atom GEmpty=>ret[]|Pair x xs=>xs <~ list_run xs ;; ret(x::xs)|_=>fail end.
Theorem list_value c:fst(list_run c)=decode_list c.
Proof.
  induction c as[t|a IHa b IHb];[destruct t;reflexivity|].
  cbn [list_run decode_list];apply bind_agrees;[exact IHb|intro;reflexivity].
Qed.
Theorem list_work c:snd(list_run c)<=3*code_size c.
Proof.
  induction c as[t|a IHa b IHb];[destruct t;cbn [list_run ret fail snd code_size];lia|].
  cbn [list_run];eapply Nat.le_trans;[apply bind_work;[exact IHb|intros;cbn [ret snd];reflexivity]|cbn [code_size];lia].
Qed.
Fixpoint fields_size xs:=match xs with []=>0|x::xs=>1+code_size x+fields_size xs end.
Theorem list_size c:forall xs,fst(list_run c)=Some xs->fields_size xs<code_size c.
Proof.
  induction c as[t|a IHa b IHb];intros xs H;[destruct t;inversion H;cbn [fields_size code_size];lia|].
  cbn [list_run] in H;rewrite bind_value in H;
    destruct(fst(list_run b))as[ys|]eqn:E;cbn [bind ret fst] in H;[|discriminate].
  inversion H;subst xs;specialize(IHb ys eq_refl);cbn [fields_size code_size];lia.
Qed.

End ExplicitDecoderExecution.
Print Assumptions ExplicitDecoderExecution.term_value.
Print Assumptions ExplicitDecoderExecution.term_work.
Print Assumptions ExplicitDecoderExecution.context_value.
Print Assumptions ExplicitDecoderExecution.context_work.
