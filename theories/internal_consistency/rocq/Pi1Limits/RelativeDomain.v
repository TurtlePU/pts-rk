(** The finite natural-ordinal margins are nested and downward closed in
    the answer-relative semantics. A membership edge itself extends a rank
    path by one, so truncating a path uses only equality reflexivity. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories HSetoidSemantics HInterpretation RelationalInterpretation.
From Pi1Limits Require RelativeR RelativeRecovery RelativeHLogic FirstOrderModel.
Unset Implicit Arguments.
Module L:=RelativeHLogic.
Section Structure.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation V:=(RelativeRecovery.interpret B M).
Local Abbreviation E:=(L.eqv B M).
Local Abbreviation R:=(L.member B M).
Local Abbreviation X:=(hs_carrier M).
Definition unary p (x:X):=V(fun _=>x)p.
Lemma current p (fits:scoped 1 p=true) v:V v p <-> unary p(v 0).
Proof. apply(L.ext B M p 1 fits);intros [|i] le;[reflexivity|lia]. Qed.
Lemma trans x y z:E x y -> E y z-> E x z.
Proof. intros xy yz;apply(L.euclid B M hm y x z);[apply L.sym,xy|exact yz];exact hm. Qed.
Lemma term_congr t v u (env:forall i,E(v i)(u i)):
 E(hs_term_denote M v t)(hs_term_denote M u t).
Proof.
 induction t;cbn;auto using (L.refl B M hm).
 destruct n;[|apply L.refl,hm].
 apply(hm (LFn1 0 (Var 0)(Var 1))_ eq_refl
   (fun i=>match i with 0=>hs_term_denote M v t|_=>hs_term_denote M u t end)),IHt.
Qed.
Lemma proper p v u (env:forall i,E(v i)(u i)):V v p <-> V u p.
Proof.
 revert v u env;induction p as [a c|f a|f a c|f a c e|p ih q jh|p ih|p ih];intros v u env;
 try solve[reflexivity].
 - pose proof(term_congr a v u env)as left;pose proof(term_congr c v u env)as right.
   split;intro h.
   + eapply trans;[apply L.sym;[exact hm|exact left]|eapply trans;[exact h|exact right]].
   + eapply trans;[exact left|eapply trans;[exact h|apply L.sym;[exact hm|exact right]]].
 - destruct f;[apply(L.mem_congr B M hm);apply term_congr,env|reflexivity].
 - cbn;now rewrite(ih _ _ env),(jh _ _ env).
 - cbn;now rewrite(ih _ _ env).
 - cbn;apply FirstOrderModel.all_ext;intro x;apply ih;intros [|i];[apply L.refl,hm|apply env].
Qed.
Definition transitive (x:X):=forall y,R y x->forall z,R z y->R z x.
Definition ordinal (x:X):=transitive x /\ forall y,R y x ->transitive y.
Definition outcome:=Or h_successor_ordinal_template (empty(Var 0)).
Definition natural (x:X):=ordinal x /\ forall y,R y x \/ E y x ->unary outcome y.
Definition margin n x:=unary(h_nat_minus_template n)x.
Fixpoint rank n (x:X):Prop:=match n with 0=>E x x| S k=>J(exists y,R x y /\rank k y)end.
Lemma ordinal_read v:V v h_ordinal_template <->ordinal(v 0).
Proof. unfold h_ordinal_template;rewrite L.conjunction;reflexivity. Qed.
Lemma nat_read v:V v h_nat_template <->natural(v 0).
Proof.
 unfold h_nat_template;rewrite L.conjunction,ordinal_read.
 unfold natural;apply and_iff_compat_l;split.
 - intros h y step;apply(proj1(current outcome eq_refl(hs_extend M y v))).
   apply h. apply(proj2(L.alternative B M (hs_extend M y v) _ _)),RelativeR.unit,step.
 - intros h y alt;pose(extended:=hs_extend M y v).
   apply(proj2(current outcome eq_refl extended)),L.stable;intro deny.
   apply(proj1(L.alternative B M extended _ _)alt);intro step;apply deny,h,step.
Qed.
Lemma rank_read n:forall v,V v(h_rank_margin_template n)<->rank n(v 0).
Proof.
 induction n as [|n ih];intro v;[reflexivity|].
 cbn [h_rank_margin_template rank];rewrite L.existential;apply RelativeR.congr;apply FirstOrderModel.ex_ext;intro x.
 rewrite L.conjunction,ih;reflexivity.
Qed.
Lemma at_margin n v: V v(h_nat_minus_template n)<->natural(v 0) /\rank n(v 0).
Proof. unfold h_nat_minus_template;rewrite L.conjunction,nat_read,rank_read;reflexivity. Qed.
Lemma weaken n x:rank(S n)x->rank n x.
Proof.
 revert x;induction n as [|n ih];intros x h;[apply L.refl,hm|].
 intros denied;apply h;intros [y [edge high]];apply denied;exists y;split;auto.
Qed.
Lemma monotone i j x:i<=j -> margin j x->margin i x.
Proof.
 unfold margin,unary;rewrite !at_margin;intros le [old paid];split;[exact old|].
 induction le;[exact paid|apply IHle,weaken,paid].
Qed.
Lemma natural_child x y:natural x->R y x->natural y.
Proof.
 intros [[top children] succ] yx;split.
 - split;[apply children,yx|intros z zy;apply children,(top y yx z zy)].
 - intros z [zy|zy];apply succ;left.
   + exact(top y yx z zy).
   + apply(proj2(L.mem_congr B M hm z y x x zy(L.refl B M hm x))),yx.
Qed.
Lemma lower n x y: margin n x -> (R y x \/ E y x) -> margin n y.
Proof.
 intros h [edge|eq].
 - apply(proj2(at_margin n _));apply(proj1(at_margin n _))in h as [old high].
   split;[exact(natural_child x y old edge)|].
   destruct n as [|i];[apply L.refl,hm|].
   apply RelativeR.unit;exists x;split;[exact edge|apply weaken,high].
 - apply(proj2(proper (h_nat_minus_template n) (fun _=>y)(fun _=>x)(fun _=>eq))),h.
Qed.
End Structure.
Print Assumptions monotone.
Print Assumptions lower.
