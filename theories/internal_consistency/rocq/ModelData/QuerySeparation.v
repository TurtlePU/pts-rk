(** Separation of a physical member column by an externally fixed scoped query. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelQuery Require Import Physical World Syntax Ports Layout Binder.
From ModelQuery Require Compiler Encode.
From ModelData Require Slice QueryColumn QuerySlice.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation rn f x := (trename (ren f) x).

Local Lemma all_points w q xs a y
    (use : forall j (f:move w j) x, proves j (cap j 0 x) ->
      proves j (QueryColumn.point (bank j) q (map (trename (ren f)) xs)
        (rn f a) (rn f y) x)) :
    proves w (QueryColumn.column (bank w) q xs a y).
Proof.
  apply universal_intro, implication_intro.
  exact (use _ (enter w (cap (up w) 0 (variable fzero))) (variable fzero) (here_rule _ _)).
Qed.

Local Lemma cell w q d xs a y r e x
    (physical : proves w (literal w certificate)) (valid : represents w q (S d) r)
    (size : length xs=d) (width : room w (S d)) (env : Syntax.layout w e xs)
    (ecap : proves w (cap w 1 e)) (xcap : proves w (cap w 0 x))
    (line : proves w (QuerySlice.receipt w r e a y)) :
    proves w (QueryColumn.point (bank w) q xs a y x).
Proof.
  apply (QuerySlice.splice _ _ _ _ _ (QuerySlice.at_x w r e a y x line xcap)).
  apply (QuerySlice.read_positive w r e x _ physical ecap xcap).
  intros j f z zcap step.
  rewrite (direct_ren q (ren f) (bank w) (bank j) _ (fields f)).
  apply (valid j f z); [cbn [map length]; now rewrite length_map,size|exact zcap|].
  apply (Layout.raised j _ _ z _ (keep f _ physical) (fit_move f _ _ ecap)
            (fit_move f _ _ xcap) zcap step (layout_move f _ _ env)).
  rewrite length_map,size. exact (room_move f _ width).
Qed.

Local Lemma from_layout w q d xs a r e
    (physical : proves w (literal w certificate)) (slices : proves w (literal w Slice.validator))
    (valid : represents w q (S d) r) (size : length xs=d) (width : room w (S d))
    (env : Syntax.layout w e xs) (rcap : proves w (cap w 2 r))
    (ecap : proves w (cap w 1 e)) (acap : proves w (cap w 0 a)) :
    proves w (QueryColumn.answer (bank w) q xs a).
Proof.
  apply (QuerySlice.choose w r e a _ slices rcap ecap acap).
  intros j f y ycap line. rewrite QueryColumn.answer_ren.
  apply (QueryColumn.put j _ _ _ y ycap), all_points.
  intros k g x xcap.
  eapply cell with (d:=d) (r:=rn g (rn f r)) (e:=rn g (rn f e)).
  - exact (keep (comp f g) _ physical).
  - exact (later g _ _ _ (later f _ _ _ valid)).
  - now rewrite !length_map.
  - exact (room_move (comp f g) _ width).
  - exact (layout_move g _ _ (layout_move f _ _ env)).
  - exact (fit_move g _ _ (fit_move f _ _ ecap)).
  - exact xcap.
  - exact (QuerySlice.receipt_move g _ _ _ _ line).
Qed.

(** The bounded witnesses for the relation and the parameter assignment are
    opened before the subset witness; the membership column quantifies over x. *)
Theorem run w q xs a
    (physical : proves w (literal w certificate)) (slices : proves w (literal w Slice.validator))
    (scope : scoped q (S (length xs))) (width : room w (S (length xs) + depth q))
    (params : Encode.admitted w xs) (acap : proves w (cap w 0 a)) :
    proves w (QueryColumn.answer (bank w) q xs a).
Proof.
  apply (Compiler.run q w (S (length xs)) _ scope physical width).
  intros j f r rcap valid. rewrite QueryColumn.answer_ren.
  pose (vals := map (trename (ren f)) xs).
  assert (allowed : Encode.admitted j vals).
  { intros u hit. apply in_map_iff in hit as [x [<- hx]]. exact (fit_move f _ _ (params x hx)). }
  assert (short : room w (S (length xs))) by (intros i hi;apply width;lia).
  apply (Encode.run j vals _ (keep f _ physical) allowed).
  - unfold vals. rewrite length_map. intros i hi;apply (room_move f _ short);lia.
  - intros k g e ecap env. rewrite QueryColumn.answer_ren.
    eapply from_layout with (d:=length xs) (r:=rn g r) (e:=e).
    + exact (keep (comp f g) _ physical).
    + exact (keep (comp f g) _ slices).
    + exact (later g _ _ _ valid).
    + now rewrite !length_map.
    + exact (room_move (comp f g) _ short).
    + exact env.
    + exact (fit_move g _ _ rcap).
    + exact ecap.
    + exact (fit_move g _ _ (fit_move f _ _ acap)).
Qed.
Print Assumptions run.
