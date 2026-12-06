(** The physical slice and an assignment-dependent relation on one model. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Moves.
From ModelQuery Require Import Physical World Syntax Ports Layout.
From ModelTruth Require Algebra.
From ModelData Require Slice.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).
Local Abbreviation rn f x := (trename(ren f)x).

Definition slice_env w r e a y := set(set(set(set(bank w)30 r)31 e)32 a)33 y.
Definition receipt w r e a y := fm (slice_env w r e a y) Slice.column.
Definition query_env w r e x := set(set(set(bank w)30 r)31 e)34 x.
Definition positive w r e x := fm (query_env w r e x) Slice.positive.

Lemma receipt_move {w j} (f:move w j) r e a y :
  proves w(receipt w r e a y) -> proves j(receipt j (rn f r)(rn f e)(rn f a)(rn f y)).
Proof. apply(move_at f); unfold slice_env;regs. Qed.
Lemma positive_ren {w j} (f:move w j) r e x :
  frename(ren f)(positive w r e x)=positive j (rn f r)(rn f e)(rn f x).
Proof. apply Cut.template_ren;unfold query_env;regs. Qed.

Theorem choose w r e a Z (slices:proves w(literal w Slice.validator))
    (rs:proves w(cap w 2 r))(es:proves w(cap w 1 e))(asize:proves w(cap w 0 a))
    (use:forall j(f:move w j)y,proves j(cap j 0 y)->
      proves j(receipt j(rn f r)(rn f e)(rn f a)y)->proves j(frename(ren f)Z)) : proves w Z.
Proof.
  pose proof(Slice.at_parameters (ctx w)(bank w) r e a slices rs es asize)as some.
  eapply (ex_open w (set(set(set(bank w)30 r)31 e)32 a) 33 (Both (Le(V 33)(V 0)) Slice.column) Z some).
  intros j f y d;apply(use j f y);[unfold cap;rewrite <-(fields f 0);exact(lhs d)|].
  pose proof(rhs d)as h;unfold receipt,slice_env;erewrite fm_ext;[exact h|regs].
Qed.
Lemma at_x w r e a y x (line:proves w(receipt w r e a y))(bx:proves w(cap w 0 x)):
  proves w(iff(pred(bank w) member x y)(conjunction(pred(bank w)member x a)(positive w r e x))).
Proof.
  exact(read _ (slice_env w r e a y) 34 0 (Algebra.equivalent (Slice.mem 34 33) (Both (Slice.mem 34 32) Slice.positive)) x line bx).
Qed.
Local Lemma open_positive w r e x Z (row:proves w(positive w r e x))
    (use:forall j(f:move w j)z, proves j(cap j 1 z)->proves j(update j(rn f e)(rn f x)z)->
      proves j(inc j(rn f r)z)->proves j(frename(ren f)Z)) : proves w Z.
Proof.
  eapply (ex_open w (query_env w r e x) 35 (Both(Le(V 35)(V 1))
        (Both(Algebra.update 31 34 35)(Algebra.incidence 30 35))) Z row).
  intros j f z d. apply(use j f z).
  - unfold cap;rewrite <-(fields f 1);exact(lhs d).
  - unfold update.
    pose proof(lhs(rhs d))as h.
    change (proves j (fm (set(set(set(fun i=>rn f(bank w i))22(rn f e))23(rn f x))24 z)
                            (Algebra.update 22 23 24))) in h.
    erewrite fm_ext;[exact h|regs].
  - unfold inc;rewrite <-(fields f 3),<-(fields f 4);exact(rhs(rhs d)).
Qed.
Local Lemma put_positive w r e x z (bz:proves w(cap w 1 z))
    (u:proves w(update w e x z)) (hit:proves w(inc w r z)) : proves w(positive w r e x).
Proof.
  apply(ex_write _ (query_env w r e x) 35 _ z),conjunction_intro;[exact bz|].
  apply conjunction_intro;assumption.
Qed.

Local Lemma arrows w A B
 (ab:forall j(f:move w j),proves j(frename(ren f)A)->proves j(frename(ren f)B))
 (ba:forall j(f:move w j),proves j(frename(ren f)B)->proves j(frename(ren f)A)) :
 proves w(iff A B).
Proof.
  apply conjunction_intro;apply implication_intro.
  - specialize(ab _ (wk w A));rewrite !Moves.form_id in ab by reflexivity. apply ab,here_rule.
  - specialize(ba _ (wk w B));rewrite !Moves.form_id in ba by reflexivity. apply ba,here_rule.
Qed.

Theorem read_positive w r e x P (banked:proves w(literal w certificate))
 (ee:proves w(cap w 1 e))(xx:proves w(cap w 0 x))
 (evaluate:forall j(f:move w j)z,proves j(cap j 1 z)->proves j(update j(rn f e)(rn f x)z)->
   proves j(iff(inc j(rn f r)z)(frename(ren f)P))) : proves w(iff(positive w r e x)P).
Proof.
  apply arrows; intros j f h.
  - rewrite positive_ren in h. apply(open_positive j _ _ _ _ h).
    intros k g z zz step hit. rewrite (sq f g e),(sq f g x) in step. rewrite (sq f g r) in hit. rewrite fq.
    exact(mp (lhs(evaluate k (comp f g) z zz step)) hit).
  - rewrite positive_ren. pose proof(transport f _ ee)as en;rewrite cap_ren in en.
    pose proof(transport f _ xx)as ob;rewrite cap_ren in ob.
    apply(Layout.child j _ _ _ (keep f _ banked) en ob).
    intros k g z zz step. rewrite positive_ren. apply(put_positive k _ _ _ z zz step).
    rewrite (sq f g e),(sq f g x) in step. rewrite (sq f g r). apply(implication_elim _ _ _ _ (rhs(evaluate k (comp f g) z zz step))).
    rewrite <-fq. exact(transport g _ h).
Qed.

Lemma splice {n} G (A B C D:formula n) (ab:derives G(iff A(conjunction B C)))
    (cd:derives G(iff C D)):derives G(iff A(conjunction B D)).
Proof.
  apply conjunction_intro;apply implication_intro.
  - pose proof(mp (under _ _ _ (lhs ab)) (here_rule G A))as bc.
    apply conjunction_intro;[exact(lhs bc)|exact(mp (under _ _ _ (lhs cd)) (rhs bc))].
  - apply(implication_elim _ _ _ _ (under _ _ _ (rhs ab))),conjunction_intro.
    + exact(lhs(here_rule G(conjunction B D))).
    + exact(mp (under _ _ _ (rhs cd)) (rhs(here_rule G(conjunction B D)))).
Qed.
Print Assumptions choose.
Print Assumptions read_positive.
