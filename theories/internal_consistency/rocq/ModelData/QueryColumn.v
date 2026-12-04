(** Bounded positive separation column on the shared scalar-object model. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Moves Rows.
From ModelQuery Require Import Physical World Syntax.
From ModelData Require Lookup.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation sh := (trename fsucc).
Definition point {n} (b:nat->term n) q xs a y x :=
  iff (pred b member x y) (conjunction (pred b member x a) (direct b q (x::xs))).
Definition column {n} (b:nat->term n) q xs a y :=
  universal (implication (less_equal v0 (sh (b 0))) (point (lifted b) q (map sh xs) (sh a) (sh y) v0)).
Definition answer {n} (b:nat->term n) q xs a :=
  existential (conjunction (less_equal v0 (sh (b 0))) (column (lifted b) q (map sh xs) (sh a) v0)).

Lemma point_ren {m n} (f:Fin m->Fin n) b b' q xs a y x
    (frame:forall i,trename f (b i)=b' i) :
  frename f (point b q xs a y x) =
  point b' q (map (trename f) xs) (trename f a) (trename f y) (trename f x).
Proof.
  unfold point,iff,pred. cbn [frename]. rewrite !Lookup.row_ren,!frame.
  now rewrite (direct_ren q f b b' _ frame).
Qed.
Lemma point_sub {m n} (f:Fin m->term n) b b' q xs a y x
    (frame:forall i,tsubst f (b i)=b' i) :
  fsubst f (point b q xs a y x) =
  point b' q (map (tsubst f) xs) (tsubst f a) (tsubst f y) (tsubst f x).
Proof.
  unfold point,iff,pred. cbn [fsubst]. rewrite !Lookup.row_sub,!frame.
  now rewrite (direct_sub q f b b' _ frame).
Qed.
Local Lemma stack_tail {m n}(f:Fin m->Fin n)(xs:list(term m)):
  map(trename(weak f))(map sh xs)=map sh(map(trename f)xs).
Proof. rewrite !map_map. apply map_ext,Cut.lift_rename. Qed.
Lemma column_ren {m n} (f:Fin m->Fin n) b b' q xs a y (frame:forall i,trename f(b i)=b' i):
  frename f(column b q xs a y)=column b' q (map(trename f)xs)(trename f a)(trename f y).
Proof.
  unfold column. cbn [frename trename]. rewrite Cut.lift_rename,frame.
  rewrite (point_ren _ _ (lifted b')); [now rewrite stack_tail,!Cut.lift_rename|].
  intro i;unfold lifted;now rewrite Cut.lift_rename,frame.
Qed.
Lemma column_sub {m n} (f:Fin m->term n) b b' q xs a y (frame:forall i,tsubst f(b i)=b' i):
  fsubst f(column b q xs a y)=column b' q (map(tsubst f)xs)(tsubst f a)(tsubst f y).
Proof.
  unfold column; cbn [fsubst tsubst]. rewrite lift_tm,frame.
  rewrite (point_sub _ _ (lifted b')); [|intro i;unfold lifted;now rewrite lift_tm,frame].
  rewrite !lift_tm,!map_map; f_equal; f_equal; f_equal. apply map_ext,lift_tm.
Qed.
Lemma answer_ren {w j} (f:move w j) q xs a :
  frename(ren f)(answer(bank w)q xs a)=answer(bank j)q(map(trename(ren f))xs)(trename(ren f)a).
Proof.
  unfold answer; cbn [frename trename]. rewrite Cut.lift_rename,fields.
  rewrite (column_ren _ _ (lifted (bank j))); [now rewrite stack_tail,Cut.lift_rename|].
  intro i;unfold lifted;now rewrite Cut.lift_rename,fields.
Qed.

Local Lemma unpack_tail {n}(t:term n) xs : map(tsubst(fin_match t variable))(map sh xs)=xs.
Proof. induction xs;cbn [map];[reflexivity|now rewrite instance_shift_term,IHxs]. Qed.
Theorem at_point w q xs a y x (all:proves w(column(bank w)q xs a y))
    (fit:proves w(cap w 0 x)):proves w(point(bank w)q xs a y x).
Proof.
  pose proof(universal_elim _ _ _ x all)as d.
  unfold instantiate in d;cbn [fsubst tsubst fin_match]in d;rewrite instance_shift_term in d.
  rewrite point_sub with(b':=bank w) in d by (intro;apply instance_shift_term).
  rewrite !instance_shift_term,unpack_tail in d. exact(implication_elim _ _ _ _ d fit).
Qed.
Theorem put w q xs a y (fit:proves w(cap w 0 y)) (col:proves w(column(bank w)q xs a y)):
  proves w(answer(bank w)q xs a).
Proof.
  apply(existential_intro _ _ _ y). unfold instantiate;cbn [fsubst tsubst fin_match].
  rewrite instance_shift_term,column_sub with(b':=bank w) by (intro;apply instance_shift_term).
  rewrite instance_shift_term,unpack_tail. now apply conjunction_intro.
Qed.
Theorem open_answer w q xs a Z (ans:proves w(answer(bank w)q xs a))
    (use:forall j(f:move w j)y,proves j(cap j 0 y) ->
       proves j(column(bank j)q(map(trename(ren f))xs)(trename(ren f)a)y) -> proves j(frename(ren f)Z)):
  proves w Z.
Proof.
  eapply existential_elim; [exact ans|].
  set (B:=conjunction (less_equal v0 (sh (bank w 0)))
       (column (lifted (bank w)) q (map sh xs) (sh a) v0)).
  pose (d:=here_rule (map(frename fsucc)(ctx w)) B).
  apply (use _ (enter w B) v0).
  - exact(conjunction_left _ _ _ _ d).
  - exact(conjunction_right _ _ _ _ d).
Qed.
Print Assumptions at_point.
Print Assumptions put.
Print Assumptions open_answer.
