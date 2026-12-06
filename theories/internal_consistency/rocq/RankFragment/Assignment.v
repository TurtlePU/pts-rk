(** Only the finitely many free slots of each source formula enter its
    arithmetic test. Their values and ranks have no numeral bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From RankCut Require Names.
From RankPrefix Require Bank.
From RankFragment Require Import Reading Filter Reference Binder.
Import FirstOrder FunctionalSyntax ListNotations.
Fixpoint term_width t:=match t with H.Var i=>S i|H.Fn0 _=>0|H.Fn1 _ t=>term_width t
 |H.Fn2 _ t u=>Nat.max(term_width t)(term_width u)end.
Fixpoint width p:=match p with
|H.Eq a b|H.Rel2 _ a b=>Nat.max(term_width a)(term_width b)
|H.Rel1 _ a=>term_width a|H.Rel3 _ a b c=>Nat.max(term_width a)(Nat.max(term_width b)(term_width c))
|H.Not p=>width p|H.Imp p q=>Nat.max(width p)(width q)|H.All p=>Nat.pred(width p)end.
Lemma term_agree {n}(v w:nat->name n)t:(forall j,j<term_width t->v j=w j)->term_at v t=term_at w t.
Proof. induction t as[i|i|[|i] t ih|i a b];cbn;intros eq;try reflexivity;[apply eq;lia|now rewrite ih]. Qed.
Lemma agree menu p:forall {n}(v w:nat->name n),(forall j,j<width p->v j=w j)->at_name menu v p=at_name menu w p.
Proof. induction p as[a b|j a|[|j] a b|j a b c|p hp q hq|p hp|p hp];intros n v w eq;cbn [width]in eq;cbn [at_name];try reflexivity.
 - rewrite (term_agree v w a),(term_agree v w b);[reflexivity|intros;apply eq;lia|intros;apply eq;lia].
 - rewrite (term_agree v w a),(term_agree v w b);[reflexivity|intros;apply eq;lia|intros;apply eq;lia].
 - rewrite(hp _ v w),(hq _ v w);[reflexivity|intros;apply eq;lia|intros;apply eq;lia].
 - now rewrite (hp _ v w eq).
 - f_equal;f_equal;f_equal;apply hp;intros [|j] small;[reflexivity|];unfold Reading.extend,L.push;now rewrite eq by lia.
Qed.
Fixpoint fields {n} k (v:nat->name n):list(term n):=match k with
 |0=>[]|S j=>fst(v 0)::snd(v 0)::fields j(fun i=>v(S i))end.
Lemma size {n} k(v:nat->name n):length(fields k v)=k+k.
Proof. revert v;induction k;intros;cbn;[reflexivity|rewrite IHk;lia]. Qed.
Lemma coordinate {n} k:forall(v:nat->name n)i,parameters(fields k v)i=if i<?k then v i else (zero,zero).
Proof. induction k;intros v i;[destruct i;reflexivity|].
 destruct i;[cbn;destruct(v 0);reflexivity|].
 change (parameters(fields(S k)v)(S i)=(if i<?k then v(S i)else(zero,zero))).
 unfold parameters;replace(S i+S i)with(S(S(i+i)))by lia;exact(IHk (fun j=>v(S j)) i).
Qed.
Lemma paid {n} G menu k(v:nat->name n)(nm:valid G menu v):Tuple.safe G(fields k v).
Proof. revert v nm;induction k;intros;[constructor|].
 pose(r:=Names.fields G _ _ (rank G menu _ _ (nm 0))).
 constructor;[exact(conjunction_left _ _ _ _ r)|constructor;[exact(conjunction_right _ _ _ _ r)|apply IHk;intro;apply nm]].
Qed.
Lemma args {n} G menu k(v:nat->name n)(nm:valid G menu v)(cl:derives G(Virtual.closed Stopped.law)):
 admitted G menu(fields k v).
Proof. intro i;rewrite coordinate;destruct(i<?k);[apply nm|exact(Bank.standard G menu 0 cl)]. Qed.
Lemma moved {n m}(f:Fin n->Fin m) k v:
 map(trename f)(fields k v)=fields k(move f v).
Proof. revert v;induction k;intros;[reflexivity|cbn [fields map];rewrite IHk;reflexivity]. Qed.
Lemma relevant menu p {n}(x:name n)(v:nat->name n):
 body menu p(fst x)(snd x)(fields(width p)v)=at_name menu(L.push x v)p.
Proof. apply agree;intros [|i] small;[now destruct x|].
 unfold L.push;rewrite coordinate,(proj2(Nat.ltb_lt i(width p)) ltac:(lia));reflexivity.
Qed.
Print Assumptions relevant.
