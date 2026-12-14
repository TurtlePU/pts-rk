From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From TableHierarchy Require Check.
From ModelQuery Require Import Physical World Syntax Ports.
From HSepAdapter Require Graph.
Import FirstOrder FunctionalSyntax.
Module T := TableHierarchy.Check.
Definition reg i := 20+i.
Definition fields w (s:nat->term(dim w)):=s 0=bank w 0 /\ s 1=bank w 5 /\ s 2=bank w 6 /\ s 3=bank w 11.
Definition moved {w j}(f:World.move w j)(s:nat->term(dim w))i := trename(ren f)(s i).
Definition setname {n}(s:nat->term n)i t:=set s(reg i)t.
Definition atom {n}(s:nat->term n) q:=fm s(T.expand q).
Lemma at_hit {n}(s:nat->term n)i t:setname s i t(reg i)=t.
Proof. unfold setname,set;now rewrite Nat.eqb_refl. Qed.
Lemma at_other {n}(s:nat->term n)i t j (apart:i<>j):setname s i t(reg j)=s(reg j).
Proof. unfold setname,set;rewrite (proj2(Nat.eqb_neq _ _));[reflexivity|unfold reg;lia]. Qed.
Lemma fields_move {w j}(f:World.move w j)s (shape:fields w s):fields j(moved f s).
Proof. destruct shape as [t [p [m h]]];unfold fields,moved;now rewrite t,p,m,h,!World.fields. Qed.
Lemma fields_set w s i y (shape:fields w s):fields w(setname s i y).
Proof. exact shape. Qed.
Lemma atom_move {w j}(f:World.move w j)s q: frename(ren f)(atom s q)=atom(moved f s)q.
Proof. apply Cut.template_ren;reflexivity. Qed.
Lemma mem_at w s x y (shape:fields w s):
 atom s(T.mem x y)=Graph.mem w(s(reg x))(s(reg y)).
Proof. destruct shape as [_ [p [m _]]].
 change(ModelData.Lookup.row(s 1)(s 2)(s(reg x))(s(reg y))=Graph.mem w(s(reg x))(s(reg y)));now rewrite p,m.
Qed.
Lemma image_at w s x y (shape:fields w s):
 atom s(T.vh x y)=Graph.image w(s(reg x))(s(reg y)).
Proof. destruct shape as [_ [p [_ h]]].
 change(ModelData.Lookup.row(s 1)(s 3)(s(reg x))(s(reg y))=Graph.image w(s(reg x))(s(reg y)));now rewrite p,h.
Qed.
Lemma put w s i q t (shape:fields w s)(fit:proves w(cap w 0 t))(d:proves w(atom(setname s i t)q)):
 proves w(atom s(T.some_ i q)).
Proof. apply(ex_write _ s (reg i)(Both(Le(V(reg i))(V 0))(T.expand q))t).
 apply conjunction_intro;[|exact d]. change(proves w(less_equal (setname s i t(reg i))(s 0))).
 rewrite at_hit,(proj1 shape);exact fit.
Qed.
Lemma open_at w s i q Z (shape:fields w s)(ex:proves w(atom s(T.some_ i q)))
 (use:forall j(f:World.move w j)t,proves j(cap j 0 t)->
 proves j(atom(setname (moved f s)i t)q)->proves j(frename(ren f)Z)):proves w Z.
Proof.
 eapply (ex_open w s (reg i)(Both(Le(V(reg i))(V 0))(T.expand q)) Z ex).
 intros j f t both;apply(use j f t);[|exact(conjunction_right _ _ _ _ both)].
 pose proof(conjunction_left _ _ _ _ both)as sm.
 change(proves j(less_equal(setname(moved f s)i t(reg i))(moved f s 0)))in sm.
 now rewrite at_hit,(proj1(fields_move f s shape)) in sm.
Qed.
Print Assumptions open_at.
