(** Evaluate a genuine Hw formula at term-valued assignments. Agreement
    with the named-register translation includes both coordinates of All. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From HierarchyTest Require Graphs Language.
From GenRule Require Rule.
From RankPrefix Require Bank Sentences Bounded.
From RankFragment Require Tuple.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Module L:=HierarchyTest.Language.
Definition name n:=(term n*term n)%type.
Definition map_pair {n m}(f:term n->term m)(x:name n):name m:=(f(fst x),f(snd x)).
Definition extend {n}(v:nat->name n):nat->name(S(S n)):=
 L.push(variable(fsucc fzero),variable fzero)(fun j=>map_pair Tuple.twice(v j)).
Fixpoint term_at {n}(v:nat->name n)t:name n:=match t with
|H.Var i=>v i|H.Fn1 0 s=>let h:=snd(term_at v s)in(h,h)|_=>(zero,zero)end.
Definition hand {n}(p q:formula n):=neg(implication p(neg q)).
Fixpoint at_name {n} menu (v:nat->name n)(p:H.formula):formula n:=match p with
|H.Eq a b=>let x:=term_at v a in let y:=term_at v b in hand(equal(fst x)(fst y))(equal(snd x)(snd y))
|H.Rel2 0 a b=>let x:=term_at v a in let y:=term_at v b in Graphs.member(fst x)(snd x)(fst y)(snd y)
|H.Imp a b=>implication(at_name menu v a)(at_name menu v b)
|H.Not a=>neg(at_name menu v a)
|H.All a=>universal(universal(implication(Bank.name menu(variable(fsucc fzero))(variable fzero))(at_name menu(extend v)a)))
|_=>falsity end.
Lemma term_align {n m}(s:Fin n->term m)v w t (eq:forall i,map_pair(tsubst s)(v i)=w i):
 map_pair(tsubst s)(term_at v t)=term_at w t.
Proof. induction t as[i|i|[|i]t ih|i a b];cbn;auto. unfold map_pair in ih|-*;cbn;now rewrite <-ih. Qed.
Lemma name_sub menu {n m}(s:Fin n->term m)a h:
 fsubst s(Bank.name menu a h)=Bank.name menu(tsubst s a)(tsubst s h).
Proof. unfold Bank.name;cbn [fsubst];rewrite RankExt.Gate.name_sub,Bank.range_sub;reflexivity. Qed.
Lemma sub menu p:forall {n m}(s:Fin n->term m)v w,(forall i,map_pair(tsubst s)(v i)=w i)->
 fsubst s(at_name menu v p)=at_name menu w p.
Proof.
 induction p as[a b|j a|[|j] a b|j a b c|p hp q hq|p hp|p hp];intros n m s v w eq;
 cbn [at_name fsubst neg hand];try reflexivity.
 - unfold hand,neg;cbn [fsubst];rewrite <-(term_align s v w a eq),<-(term_align s v w b eq);reflexivity.
 - rewrite Language.edge_sub,<-(term_align s v w a eq),<-(term_align s v w b eq);reflexivity.
 - rewrite(hp _ _ s v w eq),(hq _ _ s v w eq);reflexivity.
 - unfold neg;cbn [fsubst];now rewrite(hp _ _ s v w eq).
 - rewrite name_sub;f_equal;f_equal;f_equal;apply hp;intros [|i];[reflexivity|].
   unfold extend,L.push,map_pair;cbn [fst snd];rewrite !Tuple.tdsub,<-eq;reflexivity.
Qed.
Lemma raised menu p {n} (v:nat->name n):
 frename fsucc(at_name menu v p)=at_name menu(fun i=>map_pair(trename fsucc)(v i))p.
Proof. rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j))));
 apply sub;intro i;unfold map_pair;rewrite !(Rule.variable_terms fsucc _ (fun j=>eq_refl));reflexivity. Qed.
Lemma term_ren {n}(v w:nat->name n) f t (eq:forall i,v(f i)=w i):
 term_at v(H.ren_term f t)=term_at w t.
Proof. induction t as[i|i|[|j] t ih|i a b];cbn;congruence. Qed.
Lemma rename menu p:forall n(v w:nat->name n)f,(forall i,v(f i)=w i)->
 at_name menu v(H.ren f p)=at_name menu w p.
Proof. induction p as[a b|j a|[|j]a b|j a b c|p hp q hq|p hp|p hp];intros n v w f ok;cbn [H.ren at_name];
 try reflexivity;try now rewrite !(term_ren v w f _ ok).
 - now rewrite (hp _ v w f ok),(hq _ v w f ok).
 - now rewrite (hp _ v w f ok).
 - f_equal;f_equal;f_equal;apply hp;intros [|i];cbn [extend L.push H.up_ren];congruence.
Qed.
Definition simple f(t:expr):Prop:=match t with N _=>True|V i=>i<f|_=>False end.
Lemma widen f x:simple f x->simple (S(S f)) x.
Proof. destruct x;cbn;auto with arith. Qed.
Definition small f(r:nat->L.coordinate):=forall i,simple f(fst(r i))/\simple f(snd(r i)).
Definition eval {n}(e:nat->term n)(x:L.coordinate):name n:=(tm e(fst x),tm e(snd x)).
Lemma term_literal {n} (e:nat->term n) r v t (ok:forall i,eval e(r i)=v i):
 eval e(L.value r t)=term_at v t.
Proof. induction t as[i|i|[|j] t ih|i a b];cbn;auto. unfold eval in *;cbn;now rewrite <-ih. Qed.
Lemma previous {n}(e:nat->term n) f x (room:simple f x):
 tm(up(up e f)(S f))x=Tuple.twice(tm e x).
Proof. destruct x;cbn [simple tm]in *;try contradiction;[apply Bounded.earlier;assumption|].
 unfold Tuple.twice;now rewrite !Robinson.FiniteFold.rename_numeral. Qed.
Lemma new_pair {n}(e:nat->term n)f:
 eval(up(up e f)(S f))(V f,V(S f))=(variable(fsucc fzero),variable fzero).
Proof. unfold eval;cbn [tm fst snd];unfold up,set;rewrite !Nat.eqb_refl,(proj2(Nat.eqb_neq f(S f)) ltac:(lia));reflexivity. Qed.
Theorem literal menu p:forall {n}(e:nat->term n) f r v,small f r->(forall i,eval e(r i)=v i)->
 Sentences.read_named menu e(L.translate f r p)=at_name menu v p.
Proof.
 induction p as[a b|j a|[|j]a b|j a b c|p hp q hq|p hp|p hp];intros n e f r v fit ok;
 cbn [L.translate Sentences.read_named at_name];try reflexivity.
 - rewrite <-(term_literal e r v a ok),<-(term_literal e r v b ok);destruct(L.value r a),(L.value r b);reflexivity.
 - rewrite <-(term_literal e r v a ok),<-(term_literal e r v b ok);destruct(L.value r a),(L.value r b);reflexivity.
 - now rewrite (hp _ e f r v fit ok),(hq _ e f r v fit ok).
 - unfold L.notp,neg;cbn [Sentences.read_named];now rewrite(hp _ e f r v fit ok).
 - cbn [tm];pose(E:=new_pair e f);apply (f_equal fst) in E as X;apply (f_equal snd) in E as Y;cbn [eval tm fst snd] in X,Y;rewrite X,Y.
   f_equal;f_equal;f_equal;apply hp.
   + intros [|i];cbn [L.push fst snd simple];[lia|split;apply widen,fit].
   + intros [|i];[apply new_pair|].
     unfold eval,extend,L.push,map_pair;rewrite <-ok,!previous by apply fit;reflexivity.
Qed.
