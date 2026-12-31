From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetALU NetBatch NetVector PRAMSourceTape PRAMStencil
 PRAMStencilScript PRAMWireGrade PRAMStencilBudget RAMSourceSize RAMStencilGrade RAMScalarAvailable PRAMGeneratorRates.
Import ListNotations.
Definition environment_bound m k:=3+m*(k+2).
Lemma frame_bound f flags k m:length f<=m->fields flags k f->agents(environment f [])<=environment_bound m k.
Proof.
 intros L F;assert (C:forall i,nth i f 0<2^k) by (intro i;apply (F i)).
 assert(A:agents(chain(map nat_word f))<=1+length f*(k+2)).
 { clear L F;induction f as [|x f IH];[reflexivity|].
   assert (X:x<2^k) by apply (C 0).
   specialize(IH (fun i=>C(S i)));pose proof(proj2(number_size x k X));cbn [length map chain agents];nia. }
 cbn [environment agents chain];unfold environment_bound;nia.
Qed.
Definition row m k s:=let a:=bound s k in
  25*(1+environment_bound m k)+budget(10+5*a)+2+a.
Fixpoint estimate s m k:=let fee:=row m k s in match s with
 |constant _|input _=>fee|succ x|halve x|root x|depth x|power x=>fee+estimate x m k
 |plus x y|minus x y|times x y=>fee+estimate x m k+estimate y m k end.
Lemma row_part m k s:row m k s<=estimate s m k.
Proof. destruct s;cbn [estimate];lia. Qed.
Lemma budget_mono x y:x<=y->budget x<=budget y.
Proof. unfold budget;intro I;apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia. Qed.
Lemma num_bound flags k f s g:grade flags s=Some g->fields flags k f->agents(num f s)<=S(bound s k).
Proof. intros G F;apply number_size,(sound _ _ _ G _ _ F). Qed.
Lemma binary_children s t k: bound s k<=(2+bound s k)*(2+bound t k) /\bound t k<=(2+bound s k)*(2+bound t k).
Proof. nia. Qed.
Lemma arithmetic_budget s:forall flags g m k f,grade flags s=Some g->length f<=m->
 fields flags k f->arith_cost budget s f []<=estimate s m k.
Proof.
 induction s;intros flags g m k f G L F;pose proof(frame_bound f flags k m L F) as Env.
 all: pose proof (num_bound _ _ _ _ _ G F) as Out.
 all: cbn [estimate arith_cost];try (unfold row;lia).
 all: try solve [
   match goal with IH:forall _ _ _ _ _,grade _ ?x=_->_->_->_ |-context[arith_one _ _ _ ?y] =>
     destruct (grade flags x) as [h|] eqn:H;
     cbn [grade] in G;rewrite ?H in G;try discriminate;try (destruct h;try discriminate);
     let Child:=fresh in pose proof(num_bound _ _ _ _ _ H F) as Child;
     specialize(IH _ _ _ _ _ H L F);
     unfold arith_one,price;apply Nat.le_trans with (row m k y+estimate x m k);[|lia];
     unfold row;assert (Y:bound x k<=bound y k) by (cbn [bound];lia);
     pose proof(budget_mono (agents(num f x)+agents(num f y)) (10+5*bound y k) ltac:(lia));lia
   end].
 all: match goal with |-context[arith_two _ _ ?x ?y ?z] =>
    destruct(grade flags x) as [a|] eqn:X;destruct(grade flags y) as [b|] eqn:Y;
    cbn [grade] in G;rewrite ?X,?Y in G;try discriminate;
    pose proof(num_bound _ _ _ _ _ X F) as NX;pose proof(num_bound _ _ _ _ _ Y F) as NY;
    specialize(IHs1 _ _ _ _ _ X L F);specialize(IHs2 _ _ _ _ _ Y L F);
    pose proof(binary_children x y k) as [A B];change (bound x k<=bound z k) in A;change(bound y k<=bound z k) in B;
    unfold arith_two,price;cbn [agents];unfold row;
    pose proof(budget_mono (S(agents(num f x)+agents(num f y))+agents(num f z)) (10+5*bound z k) ltac:(lia));lia end.
Qed.
Lemma word_bound s flags g m k f:grade flags s=Some g->length f<=m->fields flags k f->
 small_word budget s f (estimate s m k).
Proof.
 intros G L F;split;[pose proof(num_bound _ _ _ _ _ G F);pose proof(row_part m k s);unfold row in *;lia|eapply arithmetic_budget;eassumption].
Qed.
Definition allowance s m k:=estimate s m k+budget(10+4*bound s k)+2*bound s k+10.
Lemma clock_bound s flags m k f:grade flags s=Some true->length f<=m->fields flags k f->
 small_clock budget s f (allowance s m k) /\indices budget (read f s) (allowance s m k).
Proof.
 intros G L F;destruct(word_bound _ _ _ _ _ _ G L F) as [A C].
 destruct(sound _ _ _ G _ _ F) as [Wide Small];specialize(Small eq_refl).
 pose proof(num_bound _ _ _ _ _ G F) as N;pose proof(proj2(port_size(read f s))) as Port.
 unfold small_clock,small_word,indices,price,allowance.
 pose proof(budget_mono (agents(num f s)+agents(port_node(read f s))) (10+4*bound s k) ltac:(lia)) as Fee.
 split;[repeat split;lia|];intros j J.
 pose proof(natural_word j);pose proof(natural_word (S j));pose proof(proj2(number_size j j H)) as JJ;pose proof(proj2(number_size (S j) (S j) H0)) as SJ.
 pose proof(budget_mono (agents(nat_word j)+agents(nat_word(S j))) (10+4*bound s k) ltac:(lia));split;lia.
Qed.
Lemma poly_power p d:polynomial p->polynomial(fun k=>(p k)^d).
Proof. intro P;induction d;[exact(poly_const 1)|cbn [Nat.pow];apply poly_mul;assumption]. Qed.
Lemma poly_budget p:polynomial p->polynomial(fun k=>budget(p k)).
Proof. intro P;unfold budget;apply poly_mul;[apply poly_const|apply poly_power,poly_add;auto using poly_const]. Qed.
Lemma poly_row m s:polynomial (fun k=>row m k s).
Proof.
 pose proof(bound_poly s);assert(U:polynomial(fun k=>10+5*bound s k)) by closepolys;pose proof(poly_budget _ U).
 unfold row,environment_bound;closepolys.
Qed.
Lemma poly_estimate s m:polynomial (estimate s m).
Proof. induction s;match goal with |- polynomial(estimate ?s ?m)=>pose proof(poly_row m s);change (polynomial (fun k=>estimate s m k)) end;cbn [estimate];closepolys. Qed.
Lemma poly_allowance s m:polynomial (allowance s m).
Proof. pose proof(poly_estimate s m);pose proof(bound_poly s);assert(U:polynomial(fun k=>10+4*bound s k)) by closepolys;pose proof(poly_budget _ U);unfold allowance;closepolys. Qed.
