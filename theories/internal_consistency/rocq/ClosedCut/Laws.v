(** Finite local arithmetic checked on every standard initial segment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation FiniteTable.
From UniformTarget Require Cut.
From ModelChoice Require Virtual.
From ModelPacking Require Reflection.
Import ListNotations FirstOrder FunctionalSyntax.

Inductive rule := az | mz | asuc | msuc | assocA | assocM | distr | monoA | monoM
 | inject | parts | positive.
Definition cell a b := Next(Plus(Times(Plus a b)(Plus a b))a).
Definition body i :=
 let a:=V 1 in let b:=V 2 in let c:=V 3 in let d:=V 4 in
 match i with
 | az=>Eq(Plus a(N 0))a | mz=>Eq(Times a(N 0))(N 0)
 | asuc=>Eq(Plus a(Next b))(Next(Plus a b))
 | msuc=>Eq(Times a(Next b))(Plus(Times a b)a)
 | assocA=>Eq(Plus a(Plus b c))(Plus(Plus a b)c)
 | assocM=>Eq(Times a(Times b c))(Times(Times a b)c)
 | distr=>Eq(Times a(Plus b c))(Plus(Times a b)(Times a c))
 | monoA=>Arr(Le b c)(Le(Plus a b)(Plus a c))
 | monoM=>Arr(Le b c)(Le(Times a b)(Times a c))
 | inject=>Arr(Eq(cell a b)(cell c d))(Both(Eq a c)(Eq b d))
 | parts=>Both(Le a(cell a b))(Le b(cell a b))
 | positive=>Not(Eq(cell a b)(N 0))
 end.
Definition rules := [az;mz;asuc;msuc;assocA;assocM;distr;monoA;monoM;inject;parts;positive].
Definition matrix := fold_right Both (Eq(N 0)(N 0)) (map body rules).
Definition local := within 1 (V 0)(within 2 (V 0)(within 3 (V 0)(within 4 (V 0)matrix))).
Lemma bounded : Reflection.bounded local.
Proof. unfold local;repeat (apply Reflection.b_all;[discriminate|]).
 unfold matrix,rules;cbn [fold_right map body cell Not];repeat constructor. Qed.
Lemma true_body i w : Validation.holds w(body i).
Proof.
 destruct i;cbn [body cell Not Validation.holds GroundLogic.value];try solve [intuition nia].
 intro eqn;apply FiniteTable.address_inj;unfold FiniteTable.address;lia.
Qed.
Lemma true_local v : Validation.holds v local.
Proof.
 unfold local.
 apply (proj2 (Reflection.all_eval _ 1 0 _ ltac:(discriminate)));intros ? ?.
 apply (proj2 (Reflection.all_eval _ 2 0 _ ltac:(discriminate)));intros ? ?.
 apply (proj2 (Reflection.all_eval _ 3 0 _ ltac:(discriminate)));intros ? ?.
 apply (proj2 (Reflection.all_eval _ 4 0 _ ltac:(discriminate)));intros ? ?.

 unfold matrix;induction rules as [|i rest ih];[reflexivity|split;[apply true_body|exact ih]].
Qed.
Definition extend (L:Virtual.condition) : Virtual.condition.
Proof.
 refine {|Virtual.test:=fun n x=>conjunction(Virtual.test L x)(fm(fun _=>x)local)|}.
 - intros;cbn [fsubst];rewrite Virtual.test_sub;f_equal;apply fm_sub;reflexivity.
 - intros;cbn [frename];rewrite Virtual.test_ren;f_equal;apply Cut.template_ren;reflexivity.
Defined.
Lemma standard L (old:Virtual.standard L) : Virtual.standard (extend L).
Proof.
 intros n G k;apply conjunction_intro;[apply old|].
 exact(proj1(Reflection.ground local bounded (fun _=>k))(true_local _) n G).
Qed.
Definition mem L {n} (x:term n) := Virtual.good (extend L)x.
Definition valuation {n} (a b c d:term n) :=
 set(set(set(set(fun _=>a)1 a)2 b)3 c)4 d.
Lemma member n G (e:nat->term n) xs i : In i xs ->
 derives G(fm e (fold_right Both (Eq(N 0)(N 0))(map body xs))) -> derives G(fm e(body i)).
Proof. induction xs as [|j js ih];[contradiction|].
 intros [<-|inside] all;[exact(conjunction_left _ _ _ _ all)|exact(ih inside(conjunction_right _ _ _ _ all))]. Qed.
Lemma read_one {n} G (e:nat->term n) i s t (nz:i<>0)
 (h:derives G(fm e(within i(V 0)s))) (small:derives G(less_equal t(e 0))) :
 derives G(fm(set e i t)s).
Proof.
 pose proof(all_read G e i (Arr(Le(V i)(V 0))s)t h) as u.
 apply (implication_elim _ _ _ _ u);cbn [fm tm];unfold set.
 rewrite PeanoNat.Nat.eqb_refl,(proj2(PeanoNat.Nat.eqb_neq _ _) (not_eq_sym nz));exact small.
Qed.
Lemma at_bound {n} L G (z a b c d:term n) i (good:derives G(mem L z)) :
 derives G(less_equal a z)->derives G(less_equal b z)->derives G(less_equal c z)->derives G(less_equal d z)->
 derives G(fm(valuation a b c d)(body i)).
Proof.
 intros A B C D.
 pose proof(conjunction_right _ _ _ _ (Virtual.local _ G z good)) as law.
 change(derives G(fm(fun _=>z)local)) in law.
 unfold local in law.
 pose proof(read_one _ _ 1 _ a ltac:(discriminate) law A) as h1.
 pose proof(read_one _ _ 2 _ b ltac:(discriminate) h1 B) as h2.
 pose proof(read_one _ _ 3 _ c ltac:(discriminate) h2 C) as h3.
 pose proof(read_one _ _ 4 _ d ltac:(discriminate) h3 D) as h4.
 pose proof(member _ _ _ rules i ltac:(destruct i;cbn;tauto) h4) as hit.
 destruct i;exact hit.
Qed.

Lemma common {n} L G (xs:list(term n)) (z:term n) Z (gz:derives G(mem L z))
 (gx:forall x, In x xs -> derives G(mem L x))
 (use:forall J b,(forall A,In A G->In A J)->derives J(mem L b)->
    derives J(less_equal z b)->(forall x,In x xs->derives J(less_equal x b))->derives J Z) : derives G Z.
Proof.
 revert G z gz gx use;induction xs as [|a xs ih];intros.
 - apply(use G z);[auto|exact gz|exact(Cut.reflexive _ _ (Virtual.old_good _ _ _ gz))|contradiction].
 - apply (ih G z gz (fun x hx=>gx x (or_intror hx))). intros J b inc gb zb inside.
   pose proof(weakening _ _ (gx a(or_introl eq_refl)) _ inc) as ga.
   eapply disjunction_elim;[exact(Cut.compare_at J b a (Virtual.old_good _ _ _ gb))| |].
   + eapply use with(b:=b);[intros F f;right;auto|apply under;exact gb|apply under;exact zb|].
     intros x [<-|inxs];[apply here_rule|apply under,inside;exact inxs].
   + eapply use with(b:=a);[intros F f;right;auto|apply under;exact ga| |].
     * eapply Cut.below_twice with(y:=b);[apply under;exact(Virtual.old_good _ _ _ ga)|apply here_rule|apply under;exact zb].
     * intros x [<-|inxs];[apply under;exact(Cut.reflexive _ _ (Virtual.old_good _ _ _ ga))|].
       eapply Cut.below_twice with(y:=b);[apply under;exact(Virtual.old_good _ _ _ ga)|apply here_rule|apply under,inside;exact inxs].
Qed.
Theorem apply_rule {n} L G (a b c d:term n) i :
 derives G(mem L a)->derives G(mem L b)->derives G(mem L c)->derives G(mem L d)->
 derives G(fm(valuation a b c d)(body i)).
Proof.
 intros A B C D;eapply(common L G [b;c;d] a);[exact A| |].
 - intros x [<-|[<-|[<-|[]]]];assumption.
 - intros J z inc good le rest;eapply at_bound;[exact good|exact le|apply rest;now left|
   apply rest;right;now left|apply rest;right;right;now left].
Qed.
Print Assumptions standard.
Print Assumptions apply_rule.
