From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetNativeReturns NetPortSymbols RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Fixpoint cell {A}(f:nat->term symbol A)(t:tree):term symbol A:=match t with Wire i=>f i|Nil=>node(Data E)[]|Blank=>node(Data B)[]|Bit b t=>node(Data(Digit b))[cell f t]
 |Leaf x=>node(Data L)[cell f x]|Fork l r=>node(Data F)[cell f l;cell f r]|Cell a b=>node(Data C)[cell f a;cell f b]
 |LeftFrame a b=>node(Data KL)[cell f a;cell f b]|RightFrame a b c=>node(Data KR)[cell f a;cell f b;cell f c]|LastFrame x=>node(Data KD)[cell f x]end.
Fixpoint drawing {A}(f:nat->term symbol A)(t:task)(o:term symbol A):graph symbol A:=match t with
 |Done xs=>equation(node(Reply(count_of(length xs)))(map(cell f)xs))o
 |NetControl.Job c x xs=>equation(cell f x)(node(Job c)(map(cell f)xs++[o]))
 |Wait k t=>drawing f t(node(Post(label k))(map(cell f)(post_slots k)++[o]))
 |Join k l r=>fresh(beside(drawing(fun i=>raise(f i))l(node(JoinLeft k)[var None;raise o]))(drawing(fun i=>raise(f i))r(var None)))
 |Waiting k xs r=>drawing f r(node(JoinRight k(count_of(length xs)))(map(cell f)xs++[o]))end.
Definition positive s:=match s with Data _|Reply _=>true|_=>false end.
Definition exchange left right i:term symbol nat:=var(if i<?left then right+i else i-left).
Definition table p n:option(graph symbol nat):=match p,n with
 |Data h,Job c=>option_map(fun t=>drawing var t(var(arity h+registers c)))(job_rule c h)
 |Reply a,Post k=>let l:=cells k in let r:=cells_of a in option_map(fun t=>drawing(exchange l r)t(var(r+l)))(return_rule(frame k(links 0 l))r)
 |Reply a,JoinLeft k=>let r:=cells_of a in Some(equation(var r)(node(JoinRight k a)(map var(seq 0 r)++[var(S r)])))
 |Reply a,JoinRight k b=>let l:=cells_of b in let r:=cells_of a in option_map(fun t=>drawing(exchange l r)t(var(r+l)))(join_rule k l r)
 |_,_=>None end.
Fixpoint bound_ok {S A}(g:graph S A):bool:=match g with fresh h=>bound_ok h&&(occurrences(free_names h)=?2)|beside l r=>bound_ok l&&bound_ok r|_=>true end.
Lemma internal_ok S A(g:graph S A):bound_ok g=true->bound_linear g.
Proof. induction g as [A|A l r|A l L r R|A sub IH];cbn [bound_ok bound_linear];try exact(fun _=>I).
 - rewrite andb_true_iff;intros [X Y];split;auto.
 - rewrite andb_true_iff,Nat.eqb_eq;intros [X Y];split;auto. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>positive p&&negb(positive n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?24)end.
Lemma all_checked:forallb(fun p=>forallb(checked p)NetPortSymbols.names)NetPortSymbols.names=true. Proof. vm_compute;reflexivity. Qed.
Theorem signature:rules_well_formed positive aux table 24.
Proof. intros p n g R;pose proof(proj1(forallb_forall _ _)all_checked p(finite p))as C;pose proof(proj1(forallb_forall _ _)C n(finite n))as G;unfold checked in G;rewrite R,!andb_true_iff,negb_true_iff,Nat.leb_le in G;destruct G as [[[[[P N] F] B] A] H];repeat split;auto using conservation,internal_ok. Qed.
