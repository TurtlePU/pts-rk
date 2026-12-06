From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From TableHierarchy Require Check Language.
From ModelQuery Require Import World Syntax Ports.
From ModelTruth Require Bridge.
From HSepAdapter Require Named Graph.
From LineInstantiate Require Import Frame Atomic.
Import ListNotations FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax.
Module L:=TableHierarchy.Language.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp d a := (implication_elim _ _ _ _ d a).
Lemma apply_all {w}(s:site w)p x (ok:proves w(cap w 0 x))(d:proves w(read s(H.All p))):
 proves w(read(bind s x ok)p).
Proof.
 apply(Ports.read _ (store s)(Named.reg(next s))0
     (Check.expand(L.interpret p (S(next s))(L.push(next s)(names s))))x d).
 change(proves w(less_equal x(store s 0)));now rewrite (proj1(frame s)).
Qed.
Lemma all_imp w (s t:site w)p q
 (step:forall j(f:move w j)x ok,proves j(implication(read(bind(moved f s)x ok)p)
                                (read(bind(moved f t)x ok)q))):
 proves w(implication(read s(H.All p))(read t(H.All q))).
Proof.
 set(A:=read s(H.All p)). set(j:=push w A).
 change(proves w(implication A (Named.atom(store t)(Check.every (next t)
    (L.interpret q (S(next t))(L.push(next t)(names t))))))).
 unfold Named.atom;rewrite Bridge.every_at,(proj1(frame t)).
 apply implication_intro,universal_intro,implication_intro.
 set(cap0:=cap(up j)0(variable fzero)). set(k:=World.extend j cap0).
 pose(g:=enter j cap0);pose(f:=comp(wk w A)g).
 assert(ok:proves k(cap k 0(variable fzero)))by exact(here_rule _ cap0).
 eapply implication_elim;[exact(step k f (variable fzero) ok)|].
 apply (@apply_all k (moved f s) p (variable fzero) ok). pose proof(transport g A (here_rule(ctx w)A))as carried.
 unfold A in carried;change(proves k(frename(ren f)(read s(H.All p))))in carried.
 now rewrite read_move in carried.
Qed.
Lemma arrow {n} G (A A' B B':formula n)(left:derives G(iff A A'))(right:derives G(iff B B')):
 derives G(iff(implication A B)(implication A' B')).
Proof.
 apply conjunction_intro;apply implication_intro,implication_intro.
 - exact(mp(under _ _ _ (under _ _ _ (lhs right)))(mp(under _ _ _(here_rule G _))
     (mp(under _ _ _ (under _ _ _(rhs left)))(here_rule _ _)))).
 - exact(mp(under _ _ _ (under _ _ _ (rhs right)))(mp(under _ _ _(here_rule G _))
     (mp(under _ _ _ (under _ _ _(lhs left)))(here_rule _ _)))).
Qed.
Theorem substitution p (lang:Theories.formula_wf Theories.TH p=true):
 forall w(s t:site w)sigma,Graph.valid w->connects s t sigma->
 proves w(agrees s t p(H.subst sigma p)).
Proof.
 induction p as [u v|b u|b u v|b u v z|p ip q iq|p ip|p ip];intros w s t sigma laws c;
 cbn [Theories.formula_wf Theories.rel1_ok Theories.rel2_ok Theories.rel3_ok] in lang;try discriminate.
 - apply andb_true_iff in lang as [left right].
   exact(Atomic.run w s t sigma true u v left right laws c).
 - destruct b;[|discriminate]. apply andb_true_iff in lang as [left right].
   exact(Atomic.run w s t sigma false u v left right laws c).
 - apply andb_true_iff in lang as [left right]. apply arrow;
     [apply ip|apply iq];assumption.
 - apply arrow;[apply ip;assumption|apply conjunction_intro;apply implication_intro,here_rule].
 - apply conjunction_intro.
   + apply all_imp;intros j f x ok. exact(lhs(ip lang j _ _ _
       (Graph.moved f laws)(connects_bind _ _ _ _ ok (connects_move f _ _ _ c)))).
   + apply all_imp;intros j f x ok. exact(rhs(ip lang j _ _ _
       (Graph.moved f laws)(connects_bind _ _ _ _ ok (connects_move f _ _ _ c)))).
Qed.
Print Assumptions substitution.
