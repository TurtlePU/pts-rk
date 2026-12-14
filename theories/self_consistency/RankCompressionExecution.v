(** Executable finite-support rank compression. Comparisons and arithmetic
    are word operations, as in Runtime; list traversal and every allocation
    are charged. No label-sized unary traversal is assumed to be free. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import RankCompression SortRenaming
  CertificateMass CertificateTraversalCost.
Import ListNotations.

Module RankCompressionExecution.
Import CertificateMass.CertificateMass CertificateTraversalCost.CertificateTraversalCost.

Fixpoint member_run x xs:bool*nat:=match xs with
  | []=>(false,1)
  | y::ys=>if Nat.eq_dec x y then(true,2)
      else let r:=member_run x ys in(fst r,2+snd r)
  end.
Lemma member_value x xs:fst(member_run x xs)=true<->In x xs.
Proof.
  induction xs as[|y ys IH];cbn [member_run fst In];[intuition discriminate|].
  destruct(Nat.eq_dec x y);[subst;tauto|rewrite IH;intuition congruence].
Qed.
Lemma member_dec x xs:fst(member_run x xs)=if in_dec Nat.eq_dec x xs then true else false.
Proof. pose proof(member_value x xs);destruct(in_dec Nat.eq_dec x xs);
  destruct(fst(member_run x xs));intuition discriminate.
Qed.
Lemma member_work x xs:snd(member_run x xs)<=2*length xs+1.
Proof. induction xs;cbn [member_run length snd];[lia|];destruct(Nat.eq_dec x a);cbn [snd];lia. Qed.

Fixpoint distinct_run xs:list nat*nat:=match xs with
  | []=>([],1)
  | x::ys=>let m:=member_run x ys in let r:=distinct_run ys in
      (if fst m then fst r else x::fst r,2+snd m+snd r)
  end.
Lemma distinct_value xs:fst(distinct_run xs)=nodup Nat.eq_dec xs.
Proof.
  induction xs;cbn [distinct_run fst nodup];[reflexivity|].
  rewrite member_dec,IHxs;destruct(in_dec Nat.eq_dec a xs);reflexivity.
Qed.
Lemma distinct_work xs:snd(distinct_run xs)<=4*(length xs+1)^2.
Proof.
  induction xs;cbn [distinct_run snd length];[cbn;lia|].
  pose proof(member_work a xs);cbn [Nat.pow] in *;nia.
Qed.
Lemma distinct_length xs:length(fst(distinct_run xs))<=length xs.
Proof. induction xs;cbn [distinct_run fst length];[lia|];destruct(fst(member_run a xs));cbn [length];lia. Qed.

Fixpoint below_run x xs:nat*nat:=match xs with
  | []=>(0,1)
  | y::ys=>let r:=below_run x ys in
      (if y<?x then S(fst r)else fst r,3+snd r)
  end.
Lemma below_value x xs:fst(below_run x xs)=length(filter(fun y=>y<?x)xs).
Proof. induction xs;cbn [below_run fst filter];[reflexivity|];destruct(a<?x);cbn [length];congruence. Qed.
Lemma below_work x xs:snd(below_run x xs)=3*length xs+1.
Proof. induction xs;cbn [below_run snd length];lia. Qed.
Definition rank_run support x:=let ds:=distinct_run support in
  let r:=below_run x(fst ds)in(fst r,1+snd ds+snd r).
Theorem rank_value support x:fst(rank_run support x)=compress support x.
Proof. unfold rank_run,compress;cbn [fst];rewrite below_value,distinct_value;reflexivity. Qed.
Theorem rank_work support x:snd(rank_run support x)<=8*(length support+1)^2.
Proof.
  unfold rank_run;cbn [snd];rewrite below_work;pose proof(distinct_work support);
  pose proof(distinct_length support);cbn [Nat.pow] in *;nia.
Qed.

Fixpoint term_run (rho:nat->nat*nat){n}(t:Term nat n):Term nat n*nat:=match t with
  | 𝓤 r=>build1(fun r=>𝓤 r)(rho r)|var i=>(var i,1)
  | Π A B=>build2(fun A B=>Π A B)(term_run rho A)(term_run rho B)
  | lam A t=>build2(@lam nat _)(term_run rho A)(term_run rho t)
  | app f u=>build2(@app nat _)(term_run rho f)(term_run rho u)
  end.
Fixpoint context_run rho{n}(G:Ctx nat n):Ctx nat n*nat:=match G with
  | ε=>(ε,1)|G&A=>build2(fun G A=>G&A)(context_run rho G)(term_run rho A)
  end.
Theorem term_value rho f(H:forall r,fst(rho r)=f r)n(t:Term nat n):
  fst(term_run rho t)=relabel f t.
Proof. induction t;cbn [term_run relabel build1 build2 fst];rewrite ?H;congruence. Qed.
Theorem context_value rho f(H:forall r,fst(rho r)=f r)n(G:Ctx nat n):
  fst(context_run rho G)=relabel_context f G.
Proof. induction G;cbn [context_run relabel_context build2 fst];f_equal;auto using term_value. Qed.
Theorem term_work rho F(H:forall r,snd(rho r)<=F)n(t:Term nat n):
  snd(term_run rho t)<=(F+1)*nodes t.
Proof. induction t;cbn [term_run build1 build2 snd nodes];try nia;match goal with|-context[snd(rho ?r)]=>pose proof(H r)end;nia. Qed.
Theorem context_work rho F(H:forall r,snd(rho r)<=F)n(G:Ctx nat n):
  snd(context_run rho G)<=(F+2)*(context_mass G+1).
Proof. induction G;cbn [context_run build2 snd context_mass];[nia|];pose proof(term_work rho F H _ t);nia. Qed.

End RankCompressionExecution.
Print Assumptions RankCompressionExecution.rank_value.
Print Assumptions RankCompressionExecution.rank_work.
Print Assumptions RankCompressionExecution.term_value.
Print Assumptions RankCompressionExecution.term_work.
Print Assumptions RankCompressionExecution.context_work.
