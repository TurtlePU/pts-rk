From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language FiniteTable Certificates GroundLogic.

Definition fixed r e:=forall v x,value(set v r x)e=value v e.
Ltac stable := unfold fixed;intros;reflexivity.
Lemma yes v c b i u (B:b<>10)(C:c<>10)(I:fixed 10 i)(U:fixed 10 u)
 (D:Nat.divide(divisor (v c)(address(value v i)(value v u)))(v b)):
 proves v(row (V c)(V b)i u).
Proof.
 destruct D as [j E]. apply(put _ _ _ j),both.
 - apply le_yes;cbn [value];unfold set;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _) B).
   unfold divisor in E;nia.
 - apply eq_yes;cbn [value index factor];rewrite I,U;unfold set;
   rewrite !Nat.eqb_refl;rewrite (proj2(Nat.eqb_neq _ _) B),(proj2(Nat.eqb_neq _ _) C);exact E.
Qed.
Lemma no v c b i u (B:b<>10)(C:c<>10)(I:fixed 10 i)(U:fixed 10 u)
 (D:~Nat.divide(divisor (v c)(address(value v i)(value v u)))(v b)):
 rejects v(row(V c)(V b)i u).
Proof.
 apply bounded_excludes;[lia|intros j _]. apply eq_no;intro E;apply D;exists j.
 cbn [value index factor]in E;rewrite I,U in E;unfold set in E;
 rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _) B),(proj2(Nat.eqb_neq _ _) C)in E;exact E.
Qed.
Definition represents (v:nat->nat) c b bound (f:nat->nat) :=
 forall i u,i<=bound->u<=bound->(Nat.divide(divisor(v c)(address i u))(v b)<->u=f i).
Lemma fun_check v c b f (C:c=2 \/ c=4)(B:b=3 \/ b=5)(R:represents v c b (v 1)f):
 proves v(functional 6 7 8 (fun i u=>row(V c)(V b)i u)(V 1)).
Proof.
 apply bounded_intro;[discriminate|intros i I]. apply bounded_intro;[discriminate|intros x X].
 apply bounded_intro;[discriminate|intros y Y].
 destruct(Nat.eq_dec x y)as [<-|N];[apply consequent,eq_yes;reflexivity|].
 apply vacuous.
 destruct(Nat.eq_dec x(f i))as [E|E].
 - apply refutes_r, no;try lia;try stable.
   destruct C as [C|C],B as [B|B];subst c b;intro H;apply N;
   cbn [value set] in *;apply (R i y I Y) in H;lia.
 - apply refutes_l,no;try lia;try stable.
   destruct C as [C|C],B as [B|B];subst c b;intro H;apply E;
   cbn [value set] in *;now apply (R i x I X).
Qed.
