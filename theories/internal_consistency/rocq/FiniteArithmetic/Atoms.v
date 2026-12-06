(** Primitive relational arithmetic in the actual finite H interpretation.
    A bound by an ordinal limits even an arbitrary element of the carrier. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories HInterpretation HSetoidSemantics HSetoidFacts
 RelationalInterpretation FullNATInterpretation.
From AppendixA Require Import FiniteCodes FiniteModel.
From EqualityPatterns Require Ordinals.
Module F := FiniteModel.
Unset Implicit Arguments.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation sat := (hs_formula_denote M).
Definition names (a:F.element k) i := F.val k a=ordinal i.
Lemma eq_names a b i j : names a i -> names b j -> (a=b <-> i=j).
Proof. intros h g;unfold names in *;split;[intros ->;apply Ordinals.ordinal_inj;congruence|
 intros ->;apply F.ext;congruence]. Qed.
Lemma member_names a b i j : names a i -> names b j -> (hs_membership M a b <-> i<j).
Proof.
 intros h g;change(member(F.val k a)(F.val k b)<->i<j);rewrite h,g,Ordinals.below;split;
 [intros [z [sm same]];apply Ordinals.ordinal_inj in same;lia|intro;exists i;auto].
Qed.
Lemma order_any rho m i j : sat rho(full_nat_translation m(le(Var i)(Var j))) <->
 hs_membership M (rho i)(rho j) \/ rho i=rho j.
Proof.
 change(sat rho(instantiate2 h_order_template(Var i)(Var j)) <-> hs_membership M (rho i)(rho j) \/ rho i=rho j).
 unfold instantiate2;rewrite hs_formula_denote_subst;unfold h_order_template;apply F.den_or.
Qed.
Lemma bounded_element rho m i j n (bound:names(rho j)n) :
 sat rho(full_nat_translation m(le(Var i)(Var j))) -> exists l,l<=n /\ names(rho i)l.
Proof.
 rewrite order_any;intros [mem|eq].
 - change(member(F.val k(rho i))(F.val k(rho j)))in mem;rewrite bound,Ordinals.below in mem;
   destruct mem as [l [sm h]];exists l;split;[lia|exact h].
 - exists n;rewrite eq;auto.
Qed.
Lemma order rho m i j x y (left:names(rho i)x)(right:names(rho j)y) :
 sat rho(full_nat_translation m(le(Var i)(Var j))) <-> x<=y.
Proof. rewrite order_any,(member_names _ _ _ _ left right),(eq_names _ _ _ _ left right);lia. Qed.
Lemma zero_at rho m i x (known:names(rho i)x):
 sat rho(full_nat_translation m(Rel1 0(Var i))) <-> x=0.
Proof.
 change(sat rho(instantiate1 h_zero_template(Var i))<->x=0);unfold instantiate1;rewrite hs_formula_denote_subst.
 unfold h_zero_template;rewrite hss_empty_denote;change(hss_empty M(rho i)<->x=0).
 destruct x as [|x];split;auto.
 - intros _ z mem;change(member(F.val k z)(F.val k(rho i)))in mem;rewrite known,Ordinals.below in mem;
   destruct mem as [j [bad _]];lia.
 - intros empty;exfalso;apply(empty(F.base k));apply(member_names (F.base k) _ 0 _ eq_refl known);lia.
 - discriminate.
Qed.
Lemma succ_at rho m i j x y (left:names(rho i)x)(right:names(rho j)y) (fit:y<=k):
 sat rho(full_nat_translation m(Rel2 1(Var i)(Var j))) <-> S x=y.
Proof.
 change(sat rho(instantiate2 h_succ_template(Var i)(Var j))<->S x=y);unfold instantiate2;rewrite hs_formula_denote_subst.
 unfold h_succ_template;rewrite Ordinals.successor;change(hss_successor M(rho i)(rho j)<->S x=y).
 split.
 - intros step;assert(sm:x<y) by (apply(member_names _ _ _ _ left right),step;now left).
   destruct y as [|z];[lia|]. assert(fz:z<=k)by lia;pose(a:=F.ordinal_element k z fz).
   assert(mem:hs_membership M a(rho j))by(apply(member_names _ _ _ _ (eq_refl: names a z) right);lia).
   apply step in mem as [eq|lt];[apply(eq_names _ _ _ _ (eq_refl:names a z) left)in eq|
     apply(member_names _ _ _ _ (eq_refl:names a z) left)in lt];lia.
 - intros <- a;change(member(F.val k a)(F.val k(rho j)) <-> a=rho i \/ member(F.val k a)(F.val k(rho i))).
   rewrite right,left,ordinal_succ;split;intros [eq|mem];[left;apply F.ext;congruence|auto|subst;auto|auto].
Qed.
End Level.
Print Assumptions bounded_element.
Print Assumptions succ_at.
