(** External recursion on the finite query. The relation witness is chosen
    before any assignment, valuation, or use of the compiled relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelQuery Require Import Physical World Syntax Ports Layout Binder.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Lemma arrow_map {n} G (A A' B B':formula n) (l:derives G(implication A' A))(r:derives G(implication B B')):
 derives G(implication(implication A B)(implication A' B')).
Proof. apply implication_intro,implication_intro.
 eapply implication_elim;[apply under,under;exact r|].
 eapply implication_elim;[apply under,here_rule|]. eapply implication_elim;[apply under,under;exact l|apply here_rule].
Qed.
Lemma compose {n} G (A B C:formula n) (l:derives G(iff A B))(r:derives G(iff B C)):derives G(iff A C).
Proof. apply conjunction_intro;apply implication_intro;eapply implication_elim;
 [apply under;exact(lhs r)|exact(mp (under _ _ _ (lhs l))(here_rule _ _))|
  apply under;exact(rhs l)|exact(mp (under _ _ _ (rhs r))(here_rule _ _))]. Qed.
Lemma not_map {n} G (A B:formula n) (l:derives G(iff A B)):derives G(iff(neg A)(neg B)).
Proof. apply conjunction_intro;apply arrow_map;try (apply implication_intro,here_rule);[exact(rhs l)|exact(lhs l)]. Qed.
Lemma imp_map {n} G (A B C D:formula n) (l:derives G(iff A B))(r:derives G(iff C D)):
 derives G(iff(implication A C)(implication B D)).
Proof. apply conjunction_intro;apply arrow_map;[exact(rhs l)|exact(lhs r)|exact(lhs l)|exact(rhs r)]. Qed.

Theorem run p : forall w d Z,scoped p d -> proves w(literal w certificate) -> room w(d+depth p) ->
 (forall j(f:move w j)r,proves j(cap j 2 r)->represents j p d r->proves j(frename(ren f)Z)) -> proves w Z.
Proof.
 induction p as [a i j|p ih|p ih q jh|p ih];intros w d Z scope cv width use.
 - destruct scope as [hi hj]. apply(atom_choose w a(numeral i)(numeral j) Z cv);
   [apply width;cbn [depth];lia|apply width;cbn [depth];lia|].
   intros v f r fit row;apply(use v f r fit). intros k g e rho size ee lo.
   pose proof(a_move g _ _ _ _ row)as post;rewrite !rename_numeral in post.
   destruct(lo i ltac:(lia))as [bi di];destruct(lo j ltac:(lia))as [bj dj].
   exact(at_atom k a _ _ _ _ _ _ post ee bi bj di dj).
 - apply(ih w d Z scope cv width). intros j f a ba ra.
   apply(unary_choose j true a _ (keep f _ cv) ba).
   intros k g r br row;rewrite fq;apply(use k (comp f g) r br).
   intros v h e rho size ee lo.
   apply(compose _ _ _ _ (negative_at v _ _ e (u_move h _ _ _ row) ee)).
   apply not_map;exact(later g _ _ _ ra v h e rho size ee lo).
 - destruct scope as [sp sqr]. cbn [depth] in width.
   apply(ih w d Z sp cv);[intros i hi;apply width;lia|]. intros j f a ba ra.
   apply(jh j d _ sqr (keep f _ cv));[apply(room_move f);intros i hi;apply width;lia|].
   intros k g b bb rb;apply(binary_choose k (trename(ren g)a)b _ (keep g _ (keep f _ cv)) (fit_move g _ _ ba)bb).
   intros v h r br row;rewrite !fq;apply(use v (comp (comp f g) h)r br).
   intros l u e rho size ee lo.
   apply(compose _ _ _ _ (arrow_at l _ _ _ e (b_move u _ _ _ row) ee)).
   apply imp_map;[exact(later h _ _ _ (later g _ _ _ ra) l u e rho size ee lo)|
                  exact(later h _ _ _ rb l u e rho size ee lo)].
 - cbn [depth] in width.
   apply(ih w (S d) Z scope cv);[intros i hi;apply width;lia|].
   intros j f a ba ra. apply(unary_choose j false a _ (keep f _ cv) ba).
   intros k g r br row;rewrite fq;apply(use k(comp f g)r br).
   intros v h e rho size ee lo.
   apply(compose _ _ _ _ (box_at v _ _ e (u_move h _ _ _ row) ee)),conjunction_intro.
   all: first [apply(forward v p d)|apply(reverse v p d)];
     [exact(keep(comp (comp f g) h)_ cv)|exact(later h _ _ _ (later g _ _ _ ra))|
      apply(room_move (comp (comp f g) h));intros i hi;apply width;lia|exact size|exact ee|exact lo].
Qed.
Print Assumptions run.
