(** The two hierarchy clauses used to evaluate a separation bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From TableHierarchy Require Check.
From ModelData Require Lookup.
From ModelQuery Require Import Physical World Syntax Ports.
Import ListNotations FirstOrder FunctionalSyntax.
Module T := TableHierarchy.Check.
Definition globals {n} (b:nat->term n) i := match i with
 |0=>b 0|1=>b 5|2=>b 6|3=>b 11|_=>zero end.
Definition laws := Both(T.expand T.v_total)(T.expand T.v_function).
Definition valid w := proves w (fm(globals(bank w))laws).
Lemma from_checked {w} (e:nat->term(dim w))
 (top:e 0=bank w 0)(period:e 1=bank w 5)(image:e 3=bank w 11)
 (h:proves w(fm e T.validator)) : valid w.
Proof.
 change(proves w(conjunction (fm(globals(bank w))(T.expand T.v_total))
                             (fm(globals(bank w))(T.expand T.v_function)))).
 apply conjunction_intro;erewrite Cut.fm_free;
 [exact(conjunction_left _ _ _ _ h)| |exact(conjunction_left _ _ _ _ (conjunction_right _ _ _ _ h))|];
 intros i used;do 4 (destruct i as [|i];[simpl in used;try discriminate;cbn [globals];congruence|]);
 do 20 (destruct i as [|i];[discriminate used|]);discriminate used.
Qed.
Lemma moved {w j} (f:move w j) (v:valid w): valid j.
Proof. unfold valid;apply (Ports.move_at f (globals(bank w)) (globals(bank j)) laws);[intros [|[|[|[|i]]]];simpl;auto using fields|exact v]. Qed.
Definition image w a b := Syntax.pred(bank w) hierarchy a b.
Definition mem w x y := Syntax.pred(bank w) member x y.
Lemma choose w a Z (v:valid w)(fit:proves w(cap w 0 a))
 (use:forall j(f:move w j) y,proves j(cap j 0 y)->proves j(image j(trename(ren f)a)y)->
  proves j(frename(ren f)Z)) : proves w Z.
Proof.
 pose proof(Ports.read _ (globals(bank w)) 20 0 (T.expand(T.some_ 1(T.vh 0 1))) a
   (conjunction_left _ _ _ _ v) fit) as ex.
 eapply (World.ex_open w _ 21 (Both(Le(V 21)(V 0))(T.expand(T.vh 0 1))) Z ex).
 intros j f y d;apply(use j f y).
 - unfold cap;rewrite <-(fields f 0);exact(conjunction_left _ _ _ _ d).
 - unfold image,pred;rewrite <-(fields f 5),<-(fields f 11);exact(conjunction_right _ _ _ _ d).
Qed.
Lemma unique w x a b (v:valid w) (fx:proves w(cap w 0 x))
 (fa:proves w(cap w 0 a))(fb:proves w(cap w 0 b))
 (ga:proves w(image w x a))(gb:proves w(image w x b)):proves w(equal a b).
Proof.
 pose(h:=conjunction_right _ _ _ _ v).
 set (last:=T.given [T.vh 0 1;T.vh 0 2](T.same 1 2)).
 pose proof(Ports.read _ (globals(bank w)) 20 0 (T.expand(T.each [1;2] last)) x h fx)as hx.
 pose proof(Ports.read _ _ 21 0 (T.expand(T.every 2 last)) a hx fa)as ha.
 pose proof(Ports.read _ _ 22 0 (T.expand last) b ha fb)as hb.
 exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ hb ga)gb).
Qed.
Lemma cap_move {w j}(f:move w j)x:proves w(cap w 0 x)->proves j(cap j 0(trename(ren f)x)).
Proof. intro d;rewrite <-(cap_ren f);apply transport,d. Qed.
Lemma image_move {w j}(f:move w j)x y:
 proves w(image w x y)->proves j(image j(trename(ren f)x)(trename(ren f)y)).
Proof. intro d;pose proof(transport f _ d)as h;unfold image,pred in *;now rewrite Lookup.row_ren,!fields in h. Qed.
Print Assumptions choose.
Print Assumptions unique.
