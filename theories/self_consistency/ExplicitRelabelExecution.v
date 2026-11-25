(** Executable relabeling of the complete source's constructor data.
    SourceTree retains every rule field and every premise. Only dependent
    indices and equality transports are erased. The value theorem identifies
    the result with the existing dependent source compression, exactly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitRuleCodes
  ExplicitSourceSize ExplicitSourceCompression RankCompression SortRenaming
  RankCompressionExecution CertificateMass.
Import ListNotations.
Module ExplicitRelabelExecution.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceSize.ExplicitSourceSize ExplicitSourceCompression.ExplicitSourceCompression
  CertificateMass.CertificateMass.
Definition ret {A}(x:A):A*nat:=(x,1).
Definition bind_run {A B}(r:A*nat)(f:A->B*nat):B*nat:=
 let s:=f(fst r)in(fst s,1+snd r+snd s).
Notation "x <~ a ;; b" :=(bind_run a(fun x=>b))(at level 100,a at next level,right associativity).
Lemma bind_work A B(r:A*nat)(f:A->B*nat)R F:snd r<=R->
 (forall a,snd(f a)<=F)->snd(bind_run r f)<=1+R+F.
Proof. intros HR HF;unfold bind_run;cbn [snd];specialize(HF(fst r));lia. Qed.
Definition map_instance(rho:nat->nat)(r:instance):instance:=match r with
 | REmpty=>REmpty
 | RExtend G A a=>RExtend (relabel_context rho G) (relabel rho A) (rho a)
 | RSort G i=>RSort (relabel_context rho G) (rho i)
 | RVariable G i=>RVariable (relabel_context rho G) i
 | RProduct G A B a b=>RProduct (relabel_context rho G) (relabel rho A) (relabel rho B) (rho a) (rho b)
 | RLambda G A B t a b=>RLambda (relabel_context rho G) (relabel rho A) (relabel rho B) (relabel rho t) (rho a) (rho b)
 | RApplication G A B f u=>RApplication (relabel_context rho G) (relabel rho A) (relabel rho B) (relabel rho f) (relabel rho u)
 | RConversion G t A B a=>RConversion (relabel_context rho G) (relabel rho t) (relabel rho A) (relabel rho B) (rho a)
 | RReflexivity G t A=>RReflexivity (relabel_context rho G) (relabel rho t) (relabel rho A)
 | RSymmetry G t u A=>RSymmetry (relabel_context rho G) (relabel rho t) (relabel rho u) (relabel rho A)
 | RTransitivity G t u v A=>RTransitivity (relabel_context rho G) (relabel rho t) (relabel rho u) (relabel rho v) (relabel rho A)
 | RBeta G A B t u a b=>RBeta (relabel_context rho G) (relabel rho A) (relabel rho B) (relabel rho t) (relabel rho u) (rho a) (rho b)
 | RProductEquality G A A' B B' a b=>RProductEquality (relabel_context rho G) (relabel rho A) (relabel rho A') (relabel rho B) (relabel rho B') (rho a) (rho b)
 | RLambdaEquality G A A' B t t' a b=>RLambdaEquality (relabel_context rho G) (relabel rho A) (relabel rho A') (relabel rho B) (relabel rho t) (relabel rho t') (rho a) (rho b)
 | RApplicationEquality G A B f f' u u'=>RApplicationEquality (relabel_context rho G) (relabel rho A) (relabel rho B) (relabel rho f) (relabel rho f') (relabel rho u) (relabel rho u')
 | REqualityConversion G t u A B a=>REqualityConversion (relabel_context rho G) (relabel rho t) (relabel rho u) (relabel rho A) (relabel rho B) (rho a)
 end.
Definition instance_run(rho:nat->nat*nat)(r:instance):instance*nat:=match r with
 | REmpty=> ret(REmpty)
 | RExtend G A a=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; a <~ rho a ;; ret(RExtend G A a)
 | RSort G i=> G <~ RankCompressionExecution.context_run rho G ;; i <~ rho i ;; ret(RSort G i)
 | RVariable G i=> G <~ RankCompressionExecution.context_run rho G ;; ret(RVariable G i)
 | RProduct G A B a b=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; a <~ rho a ;; b <~ rho b ;; ret(RProduct G A B a b)
 | RLambda G A B t a b=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; t <~ RankCompressionExecution.term_run rho t ;; a <~ rho a ;; b <~ rho b ;; ret(RLambda G A B t a b)
 | RApplication G A B f u=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; f <~ RankCompressionExecution.term_run rho f ;; u <~ RankCompressionExecution.term_run rho u ;; ret(RApplication G A B f u)
 | RConversion G t A B a=> G <~ RankCompressionExecution.context_run rho G ;; t <~ RankCompressionExecution.term_run rho t ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; a <~ rho a ;; ret(RConversion G t A B a)
 | RReflexivity G t A=> G <~ RankCompressionExecution.context_run rho G ;; t <~ RankCompressionExecution.term_run rho t ;; A <~ RankCompressionExecution.term_run rho A ;; ret(RReflexivity G t A)
 | RSymmetry G t u A=> G <~ RankCompressionExecution.context_run rho G ;; t <~ RankCompressionExecution.term_run rho t ;; u <~ RankCompressionExecution.term_run rho u ;; A <~ RankCompressionExecution.term_run rho A ;; ret(RSymmetry G t u A)
 | RTransitivity G t u v A=> G <~ RankCompressionExecution.context_run rho G ;; t <~ RankCompressionExecution.term_run rho t ;; u <~ RankCompressionExecution.term_run rho u ;; v <~ RankCompressionExecution.term_run rho v ;; A <~ RankCompressionExecution.term_run rho A ;; ret(RTransitivity G t u v A)
 | RBeta G A B t u a b=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; t <~ RankCompressionExecution.term_run rho t ;; u <~ RankCompressionExecution.term_run rho u ;; a <~ rho a ;; b <~ rho b ;; ret(RBeta G A B t u a b)
 | RProductEquality G A A' B B' a b=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; A' <~ RankCompressionExecution.term_run rho A' ;; B <~ RankCompressionExecution.term_run rho B ;; B' <~ RankCompressionExecution.term_run rho B' ;; a <~ rho a ;; b <~ rho b ;; ret(RProductEquality G A A' B B' a b)
 | RLambdaEquality G A A' B t t' a b=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; A' <~ RankCompressionExecution.term_run rho A' ;; B <~ RankCompressionExecution.term_run rho B ;; t <~ RankCompressionExecution.term_run rho t ;; t' <~ RankCompressionExecution.term_run rho t' ;; a <~ rho a ;; b <~ rho b ;; ret(RLambdaEquality G A A' B t t' a b)
 | RApplicationEquality G A B f f' u u'=> G <~ RankCompressionExecution.context_run rho G ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; f <~ RankCompressionExecution.term_run rho f ;; f' <~ RankCompressionExecution.term_run rho f' ;; u <~ RankCompressionExecution.term_run rho u ;; u' <~ RankCompressionExecution.term_run rho u' ;; ret(RApplicationEquality G A B f f' u u')
 | REqualityConversion G t u A B a=> G <~ RankCompressionExecution.context_run rho G ;; t <~ RankCompressionExecution.term_run rho t ;; u <~ RankCompressionExecution.term_run rho u ;; A <~ RankCompressionExecution.term_run rho A ;; B <~ RankCompressionExecution.term_run rho B ;; a <~ rho a ;; ret(REqualityConversion G t u A B a)
 end.
Theorem instance_value rho f(H:forall r,fst(rho r)=f r)ri:
 fst(instance_run rho ri)=map_instance f ri.
Proof.
 destruct ri;cbn [instance_run bind_run ret fst map_instance];
 repeat rewrite RankCompressionExecution.term_value with(f:=f)by exact H;
 repeat rewrite RankCompressionExecution.context_value with(f:=f)by exact H;
 repeat rewrite H;reflexivity.
Qed.
Theorem instance_work rho F(H:forall r,snd(rho r)<=F)ri:
 snd(instance_run rho ri)<=32*(F+2)*instance_mass ri.
Proof.
 destruct ri;cbn [instance_run bind_run ret snd instance_mass].
 all: repeat match goal with
 | |-context[@snd ?T nat(@RankCompressionExecution.term_run ?rr ?n ?t)]=>
   let z:=fresh "z"in let E:=fresh "E"in remember(snd(RankCompressionExecution.term_run rr t))as z eqn:E;
   pose proof(RankCompressionExecution.term_work rr F H n t);rewrite <-E in *
 | |-context[@snd ?T nat(@RankCompressionExecution.context_run ?rr ?n ?G)]=>
   let z:=fresh "z"in let E:=fresh "E"in remember(snd(RankCompressionExecution.context_run rr G))as z eqn:E;
   pose proof(RankCompressionExecution.context_work rr F H n G);rewrite <-E in *
 | |-context[snd(?rr ?r)]=>let z:=fresh "z"in let E:=fresh "E"in remember(snd(rr r))as z eqn:E;
   pose proof(H r);rewrite <-E in *
 end.
 all: nia.
Qed.
Inductive SourceTree:=Node:instance->list SourceTree->SourceTree.
Fixpoint map_source rho(t:SourceTree):SourceTree:=match t with
 |Node r ts=>Node(map_instance rho r)(map(map_source rho)ts)end.
Fixpoint children_run(get:SourceTree->SourceTree*nat)(ts:list SourceTree):list SourceTree*nat:=match ts with
 |[]=>([],1)|t::ts=>let tr:=get t in let rest:=children_run get ts in
   (fst tr::fst rest,2+snd tr+snd rest)end.
Fixpoint source_run rho(t:SourceTree):SourceTree*nat:=match t with
 |Node r ts=>let rr:=instance_run rho r in let children:=children_run(source_run rho)ts in
   (Node(fst rr)(fst children),2+snd rr+snd children)end.
Fixpoint source_mass(t:SourceTree):nat:=match t with
 |Node r ts=>1+instance_mass r+fold_right(fun t s=>source_mass t+s)0 ts end.

Fixpoint erase_context {n G} (d : @wf n G) : SourceTree :=
  match d with
  | wf_empty => Node REmpty []
  | wf_extend G A a p => Node (RExtend G A a) [erase_typing p]
  end
with erase_typing {n G t A} (d : @typ n G t A) : SourceTree :=
  match d with
  | typ_sort G i p => Node (RSort G i) [erase_context p]
  | typ_variable G i p => Node (RVariable G i) [erase_context p]
  | typ_product G A B a b p q => Node (RProduct G A B a b) [erase_typing p;erase_typing q]
  | typ_lambda G A B t a b p q s => Node (RLambda G A B t a b) [erase_typing p;erase_typing q;erase_typing s]
  | typ_application G A B f u p q => Node (RApplication G A B f u) [erase_typing p;erase_typing q]
  | typ_conversion G t A B a p q => Node (RConversion G t A B a) [erase_typing p;erase_equality q]
  end
with erase_equality {n G t u A} (d : @equal n G t u A) : SourceTree :=
  match d with
  | equal_reflexive G t A p => Node (RReflexivity G t A) [erase_typing p]
  | equal_symmetric G t u A p => Node (RSymmetry G t u A) [erase_equality p]
  | equal_transitive G t u v A p q => Node (RTransitivity G t u v A) [erase_equality p;erase_equality q]
  | equal_beta G A B t u a b p q s v => Node (RBeta G A B t u a b) [erase_typing p;erase_typing q;erase_typing s;erase_typing v]
  | equal_product G A A' B B' a b p q => Node (RProductEquality G A A' B B' a b) [erase_equality p;erase_equality q]
  | equal_lambda G A A' B t t' a b p q s => Node (RLambdaEquality G A A' B t t' a b) [erase_equality p;erase_equality q;erase_typing s]
  | equal_application G A B f f' u u' p q => Node (RApplicationEquality G A B f f' u u') [erase_equality p;erase_equality q]
  | equal_conversion G t u A B a p q => Node (REqualityConversion G t u A B a) [erase_equality p;erase_equality q]
  end.

Fixpoint gather_run(ts:list(SourceTree*nat)):list SourceTree*nat:=match ts with
 |[]=>([],1)|t::ts=>let rest:=gather_run ts in(fst t::fst rest,2+snd t+snd rest)end.
Definition assemble r ts:SourceTree*nat:=let children:=gather_run ts in
 (Node r(fst children),3+snd children).
Fixpoint erase_context_run {n G} (d : @wf n G) : SourceTree*nat :=
  match d with
  | wf_empty => assemble REmpty []
  | wf_extend G A a p => assemble (RExtend G A a) [erase_typing_run p]
  end
with erase_typing_run {n G t A} (d : @typ n G t A) : SourceTree*nat :=
  match d with
  | typ_sort G i p => assemble (RSort G i) [erase_context_run p]
  | typ_variable G i p => assemble (RVariable G i) [erase_context_run p]
  | typ_product G A B a b p q => assemble (RProduct G A B a b) [erase_typing_run p;erase_typing_run q]
  | typ_lambda G A B t a b p q s => assemble (RLambda G A B t a b) [erase_typing_run p;erase_typing_run q;erase_typing_run s]
  | typ_application G A B f u p q => assemble (RApplication G A B f u) [erase_typing_run p;erase_typing_run q]
  | typ_conversion G t A B a p q => assemble (RConversion G t A B a) [erase_typing_run p;erase_equality_run q]
  end
with erase_equality_run {n G t u A} (d : @equal n G t u A) : SourceTree*nat :=
  match d with
  | equal_reflexive G t A p => assemble (RReflexivity G t A) [erase_typing_run p]
  | equal_symmetric G t u A p => assemble (RSymmetry G t u A) [erase_equality_run p]
  | equal_transitive G t u v A p q => assemble (RTransitivity G t u v A) [erase_equality_run p;erase_equality_run q]
  | equal_beta G A B t u a b p q s v => assemble (RBeta G A B t u a b) [erase_typing_run p;erase_typing_run q;erase_typing_run s;erase_typing_run v]
  | equal_product G A A' B B' a b p q => assemble (RProductEquality G A A' B B' a b) [erase_equality_run p;erase_equality_run q]
  | equal_lambda G A A' B t t' a b p q s => assemble (RLambdaEquality G A A' B t t' a b) [erase_equality_run p;erase_equality_run q;erase_typing_run s]
  | equal_application G A B f f' u u' p q => assemble (RApplicationEquality G A B f f' u u') [erase_equality_run p;erase_equality_run q]
  | equal_conversion G t u A B a p q => assemble (REqualityConversion G t u A B a) [erase_equality_run p;erase_equality_run q]
  end.

Theorem erasure_value:
 (forall n G(d:@wf n G),fst(erase_context_run d)=erase_context d)/\
 (forall n G t A(d:@typ n G t A),fst(erase_typing_run d)=erase_typing d)/\
 (forall n G t u A(d:@equal n G t u A),fst(erase_equality_run d)=erase_equality d).
Proof.
 apply certificate_induction;intros;cbn [erase_context_run erase_typing_run erase_equality_run
  erase_context erase_typing erase_equality assemble gather_run fst];congruence.
Qed.
Theorem erasure_work:
 (forall n G(d:@wf n G),snd(erase_context_run d)<=16*context_size d)/\
 (forall n G t A(d:@typ n G t A),snd(erase_typing_run d)<=16*typing_size d)/\
 (forall n G t u A(d:@equal n G t u A),snd(erase_equality_run d)<=16*equality_size d).
Proof.
 apply certificate_induction;intros;cbn [erase_context_run erase_typing_run erase_equality_run
  context_size typing_size equality_size assemble gather_run snd];unfold local_mass;lia.
Qed.

Theorem source_value rho f(H:forall r,fst(rho r)=f r):forall t,
 fst(source_run rho t)=map_source f t.
Proof.
 fix IH 1;intros[r ts];cbn [source_run map_source fst].
 rewrite(instance_value rho f H);f_equal.
 induction ts as[|t ts IT];cbn [children_run fst map];[reflexivity|].
 rewrite IH,IT;reflexivity.
Qed.
Theorem source_work rho F(H:forall r,snd(rho r)<=F):forall t,
 snd(source_run rho t)+2<=64*(F+2)*source_mass t.
Proof.
 fix IH 1;intros[r ts];cbn [source_run source_mass snd].
 pose proof(instance_work rho F H r)as HR.
 assert(HC:snd(children_run(source_run rho)ts)<=
   1+64*(F+2)*fold_right(fun t s=>source_mass t+s)0 ts).
 { induction ts as[|t ts IT];cbn [children_run snd fold_right];[lia|].
   pose proof(IH t);nia. }
 nia.
Qed.
Theorem erased_mass:
 (forall n G(d:@wf n G),source_mass(erase_context d)<=context_size d)/\
 (forall n G t A(d:@typ n G t A),source_mass(erase_typing d)<=typing_size d)/\
 (forall n G t u A(d:@equal n G t u A),source_mass(erase_equality d)<=equality_size d).
Proof.
 apply certificate_induction;intros;cbn [erase_context erase_typing erase_equality source_mass fold_right
  context_size typing_size equality_size];unfold local_mass;lia.
Qed.
Lemma typing_type_cast n G t A B (p : @typ n G t B) (E : A = B) :
  erase_typing (eq_rect_r (fun T => typ G t T) p E) = erase_typing p.
Proof. destruct E; reflexivity. Qed.
Lemma typing_rank_cast n G t a b (p : @typ n G t (𝓤 b)) (E : a = b) :
  erase_typing (eq_rect_r (fun k => typ G t (𝓤 k)) p E) = erase_typing p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_type_cast n G t u A B (p : @equal n G t u B) (E : A = B) :
  erase_equality (eq_rect_r (fun T => equal G t u T) p E) = erase_equality p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_rank_cast n G t u a b (p : @equal n G t u (𝓤 b)) (E : a = b) :
  erase_equality (eq_rect_r (fun k => equal G t u (𝓤 k)) p E) = erase_equality p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_target_cast n G t u v A (p : @equal n G t v A) (E : u = v) :
  erase_equality (eq_rect_r (fun T => equal G t T A) p E) = erase_equality p.
Proof. destruct E; reflexivity. Qed.

Theorem compression_erasure:
 (forall n G(d:@wf n G)support H,
   erase_context(map_context support d H)=map_source(compress support)(erase_context d))/\
 (forall n G t A(d:@typ n G t A)support H,
   erase_typing(map_typing support d H)=map_source(compress support)(erase_typing d))/\
 (forall n G t u A(d:@equal n G t u A)support H,
   erase_equality(map_equal support d H)=map_source(compress support)(erase_equality d)).
Proof.
 apply certificate_induction;intros.
 all: cbn [map_context map_typing map_equal].
 all: fold (@map_context support) (@map_typing support) (@map_equal support).
  all: repeat match goal with
    | |- erase_typing (eq_rect_r ?F ?p ?E) = _ =>
      etransitivity; [first [exact (typing_rank_cast _ _ _ _ _ p E)|exact (typing_type_cast _ _ _ _ _ p E)]|]
    | |- erase_equality (eq_rect_r ?F ?p ?E) = _ =>
      etransitivity; [first [exact (equality_rank_cast _ _ _ _ _ _ p E)|
        exact (equality_type_cast _ _ _ _ _ _ p E)|exact (equality_target_cast _ _ _ _ _ _ p E)]|]
    end.
 all: repeat first[rewrite typing_type_cast|rewrite typing_rank_cast|
   rewrite equality_type_cast|rewrite equality_rank_cast|rewrite equality_target_cast].
 all: cbn [erase_context erase_typing erase_equality map_source map_instance map].
 all: fold (@map_context support) (@map_typing support) (@map_equal support).
 all: repeat match goal with IH:forall support H,_=_ |- _=>rewrite IH;clear IH end.
  all: repeat match goal with
    | IH : forall s H, _ = _ |- context [@erase_typing ?n ?G ?t ?A (@map_typing ?s ?k ?D ?u ?B ?d ?H)] =>
      let E := fresh "Esize" in
      assert (E : @erase_typing n G t A (@map_typing s k D u B d H) = map_source(compress s)(erase_typing d))
        by exact (IH s H); rewrite E; clear E
    | IH : forall s H, _ = _ |- context [@erase_equality ?n ?G ?t ?u ?A (@map_equal ?s ?k ?D ?v ?w ?B ?d ?H)] =>
      let E := fresh "Esize" in
      assert (E : @erase_equality n G t u A (@map_equal s k D v w B d H) = map_source(compress s)(erase_equality d))
        by exact (IH s H); rewrite E; clear E
    end.
 all: reflexivity.
Qed.
Theorem compression_value n G t A(d:@typ n G t A):
 fst(source_run(RankCompressionExecution.rank_run(typing_support d))(erase_typing d))=
 erase_typing(compress_typing d).
Proof.
 rewrite source_value with(f:=compress(typing_support d))by apply RankCompressionExecution.rank_value.
 symmetry;apply(proj1(proj2 compression_erasure)).
Qed.
Theorem compression_work n G t A(d:@typ n G t A)N:
 typing_size d<=N->length(typing_support d)<=N->
 snd(source_run(RankCompressionExecution.rank_run(typing_support d))(erase_typing d))<=
 64*(8*(N+1)^2+2)*N.
Proof.
 intros HD HS.
 pose proof(source_work(RankCompressionExecution.rank_run(typing_support d))
   (8*(N+1)^2)ltac:(intro r;eapply Nat.le_trans;[apply RankCompressionExecution.rank_work|
    apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia])(erase_typing d))as HW.
 pose proof(proj1(proj2 erased_mass) _ _ _ _ d);nia.
Qed.

End ExplicitRelabelExecution.
Print Assumptions ExplicitRelabelExecution.instance_value.
Print Assumptions ExplicitRelabelExecution.instance_work.
Print Assumptions ExplicitRelabelExecution.source_value.
Print Assumptions ExplicitRelabelExecution.source_work.
Print Assumptions ExplicitRelabelExecution.compression_value.
Print Assumptions ExplicitRelabelExecution.compression_work.
Print Assumptions ExplicitRelabelExecution.erasure_work.
