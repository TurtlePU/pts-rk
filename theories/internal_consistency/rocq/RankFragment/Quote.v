(** Give a scoped object-R formula fresh numerical registers for bounded search. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Logic.
From RankPrefix Require Policy.
Import FirstOrder FunctionalSyntax.

Fixpoint expression {d} (t:term d) : (Fin d -> nat) -> expr :=
 match t with
 | variable i => fun r => V(r i)
 | zero => fun _ => N 0
 | successor s => fun r => Next(expression s r)
 | addition s t => fun r => Plus(expression s r)(expression t r)
 | multiplication s t => fun r => Times(expression s r)(expression t r)
 end.
Definition push {d} (f:nat)(r:Fin d->nat):=fin_match f r.
Fixpoint encode {d} (p:formula d): nat -> (Fin d->nat) -> form :=
 match p with
 | equal s t => fun _ r=>bin Id(expression s r)(expression t r)
 | less_equal s t => fun _ r=>bin Le(expression s r)(expression t r)
 | falsity=>fun _ _=>bot
 | implication p q=>fun f r=>imp(encode p f r)(encode q f r)
 | conjunction p q=>fun f r=>meet(encode p f r)(encode q f r)
 | disjunction p q=>fun f r=>union(encode p f r)(encode q f r)
 | universal p=>fun f r=>all f(encode p (S f)(push f r))
 | existential p=>fun f r=>ex f(encode p (S f)(push f r))
 end.
Lemma term_read {d n}(t:term d) r (e:nat->term n):
 tm e(expression t r)=tsubst(fun i=>e(r i))t.
Proof. induction t;cbn;congruence. Qed.
Lemma term_free {d}(t:term d) r k (unused:forall i,r i<>k):
 Cut.in_term k(expression t r)=false.
Proof. induction t;cbn;try reflexivity; try assumption; try now rewrite IHt1,IHt2. apply Nat.eqb_neq;congruence. Qed.
Lemma raised_env {d n} (e:nat->term n) f (r:Fin d->nat)(room:forall i,r i<f) u:
 up e f(push f r u)=lift_sub(fun i=>e(r i))u.
Proof. dependent elimination u;unfold up,set;cbn [push lift_sub fin_match].
 - now rewrite Nat.eqb_refl.
 - match goal with |-context[r ?i =? f]=>destruct(Nat.eqb_spec(r i)f);[pose proof(room i);lia|reflexivity] end.
Qed.
Lemma room_next {d} f(r:Fin d->nat)(room:forall i,r i<f):forall u,push f r u<S f.
Proof. intro u;dependent elimination u;cbn;[lia|apply Nat.lt_lt_succ_r,room]. Qed.
Lemma read_encode C {d} (p:formula d):forall {n}(e:nat->term n) f r,(forall i,r i<f)->
 read C e(encode p f r)=fsubst(fun i=>e(r i))p.
Proof.
 induction p;intros;cbn [encode read fsubst];try (unfold bin;cbn [read evaluate];now rewrite !term_read);
 try reflexivity;f_equal;auto.
 all:rewrite (IHp _ (up e f) (S f) (push f r) (room_next _ _ H));exact(fsubst_ext _ _ p (raised_env e f r H)).
Qed.
Lemma scope {d}(p:formula d):forall f r k,(forall i,r i<>k)->free k(encode p f r)=false.
Proof.
 induction p;intros f r k ne;cbn [encode free bin Cut.in_term];try (rewrite !term_free by assumption;reflexivity);
 try reflexivity;try now rewrite IHp1,IHp2 by assumption.
 all:destruct(Nat.eqb_spec k f)as[->|nf];[reflexivity|cbn;apply IHp;intro u;dependent elimination u;cbn;congruence].
Qed.

Definition two {X:Type}(x y:X):Fin 2->X:=fin_match x(fun _=>y).
Definition binary (p:formula 2):Policy.pattern.
Proof.
 refine {|Policy.syntax:=fun i b=>encode p (S(Nat.max i b))(two i b);
          Policy.meaning:=fun n x y=>fsubst(two x y)p|}.
 - intros k i b ni nb;apply scope;intro u;dependent elimination u;cbn;congruence.
 - intros;rewrite read_encode;[apply fsubst_ext;intro u;dependent elimination u;reflexivity|intro u;dependent elimination u;cbn;lia].
Defined.
Print Assumptions read_encode.
Print Assumptions binary.
