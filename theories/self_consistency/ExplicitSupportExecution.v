(** Source support collection, with list copying charged explicitly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitSourceCompression
  ExplicitSourceSize CertificateTraversalCost.
Import ListNotations.
Module ExplicitSupportExecution.
Import ExplicitJudgments.ExplicitJudgments ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitSourceSize.ExplicitSourceSize CertificateTraversalCost.CertificateTraversalCost.
Fixpoint append_run {A}(xs ys:list A):list A*nat:=match xs with
 | []=>(ys,1)|x::xs=>build1(List.cons x)(append_run xs ys)end.
Lemma append_value A(xs ys:list A):fst(append_run xs ys)=xs++ys.
Proof. induction xs;cbn [append_run build1 fst List.app];congruence. Qed.
Lemma append_work A(xs ys:list A):snd(append_run xs ys)=length xs+1.
Proof. induction xs;cbn [append_run build1 snd length];lia. Qed.
Definition join_run {A}(x y:list A*nat):list A*nat:=
 let r:=append_run(fst x)(fst y)in(fst r,1+snd x+snd y+snd r).
Lemma join_value A(x y:list A*nat):fst(join_run x y)=fst x++fst y.
Proof. unfold join_run;cbn [fst];apply append_value. Qed.
Lemma join_work A(x y:list A*nat):snd(join_run x y)=2+snd x+snd y+length(fst x).
Proof. unfold join_run;cbn [snd];rewrite append_work;lia. Qed.

Fixpoint context_run {n G} (d : @wf n G) : list nat * nat :=
  match d with
  | wf_empty => ([],1)
  | wf_extend _ _ _ p => typing_run p
  end
with typing_run {n G t A} (d : @typ n G t A) : list nat * nat :=
  match d with
  | typ_sort _ _ p | typ_variable _ _ p => context_run p
  | typ_product _ _ _ a _ p q => build1 (List.cons a) (join_run (typing_run p) (typing_run q))
  | typ_lambda _ _ _ _ _ _ p q s => join_run (typing_run p) (join_run (typing_run q) (typing_run s))
  | typ_application _ _ _ _ _ p q => join_run (typing_run p) (typing_run q)
  | typ_conversion _ _ _ _ _ p q => join_run (typing_run p) (equality_run q)
  end
with equality_run {n G t u A} (d : @equal n G t u A) : list nat * nat :=
  match d with
  | equal_reflexive _ _ _ p => typing_run p
  | equal_symmetric _ _ _ _ p => equality_run p
  | equal_transitive _ _ _ _ _ p q => join_run (equality_run p) (equality_run q)
  | equal_beta _ _ _ _ _ _ _ p q s v => join_run (typing_run p) (join_run (typing_run q) (join_run (typing_run s) (typing_run v)))
  | equal_product _ _ _ _ _ a _ p q => build1 (List.cons a) (join_run (equality_run p) (equality_run q))
  | equal_lambda _ _ _ _ _ _ _ _ p q s => join_run (equality_run p) (join_run (equality_run q) (typing_run s))
  | equal_application _ _ _ _ _ _ _ p q => join_run (equality_run p) (equality_run q)
  | equal_conversion _ _ _ _ _ _ p q => join_run (equality_run p) (equality_run q)
  end.

Theorem support_value:
 (forall n G(d:@wf n G),fst(context_run d)=context_support d)/\
 (forall n G t A(d:@typ n G t A),fst(typing_run d)=typing_support d)/\
 (forall n G t u A(d:@equal n G t u A),fst(equality_run d)=equality_support d).
Proof.
 apply certificate_induction;intros;cbn [context_run typing_run equality_run
  context_support typing_support equality_support build1 fst];
 repeat rewrite join_value;congruence.
Qed.
Theorem support_size:
 (forall n G(d:@wf n G),length(context_support d)<=context_size d)/\
 (forall n G t A(d:@typ n G t A),length(typing_support d)<=typing_size d)/\
 (forall n G t u A(d:@equal n G t u A),length(equality_support d)<=equality_size d).
Proof.
 apply certificate_induction;intros;cbn [context_support typing_support equality_support
  context_size typing_size equality_size length];repeat rewrite length_app;unfold local_mass;lia.
Qed.
Theorem support_work:
 (forall n G(d:@wf n G)N,context_size d<=N->snd(context_run d)<=16*(N+1)*context_size d)/\
 (forall n G t A(d:@typ n G t A)N,typing_size d<=N->snd(typing_run d)<=16*(N+1)*typing_size d)/\
 (forall n G t u A(d:@equal n G t u A)N,equality_size d<=N->snd(equality_run d)<=16*(N+1)*equality_size d).
Proof.
 apply certificate_induction;intros;
 cbn [context_size typing_size equality_size] in *;unfold local_mass in *.
 all: repeat match goal with IH:forall N,_<=N->_ |- _=>specialize(IH N ltac:(lia))end.
 all: cbn [context_run typing_run equality_run build1 snd];repeat rewrite join_work.
 all: repeat rewrite join_value;repeat rewrite length_app.
 all: repeat first[rewrite(proj1 support_value)|rewrite(proj1(proj2 support_value))|rewrite(proj2(proj2 support_value))].
 all: repeat match goal with |-context[length(?f ?d)]=>
   let E:=fresh "E" in let z:=fresh "z" in remember(length(f d))as z eqn:E;
   let H:=fresh "HS" in assert(H:z<=N)by(subst z;eapply Nat.le_trans;
     [first[apply(proj1 support_size)|apply(proj1(proj2 support_size))|apply(proj2(proj2 support_size))]|lia])end.
 all: nia.
Qed.
End ExplicitSupportExecution.
Print Assumptions ExplicitSupportExecution.support_value.
Print Assumptions ExplicitSupportExecution.support_work.
