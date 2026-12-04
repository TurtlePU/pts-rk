From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From TableHierarchy Require Language.
From ModelQuery Require Import World Syntax.
From HSepAdapter Require Spine Trace Graph Named.
From TermInstances Require Atoms.
From LineInstantiate Require Import Frame.
Import FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax.
Definition binary flag u v := if flag:bool then H.Eq u v else Theories.mem u v.
Lemma subst_binary sigma b u v:H.subst sigma(binary b u v)=binary b(H.subst_term sigma u)(H.subst_term sigma v).
Proof. destruct b;reflexivity. Qed.
Lemma path_ext m : forall f i K J,(forall l x,K l x=J l x)->Spine.path m f i K=Spine.path m f i J.
Proof. induction m;intros;cbn [Spine.path];[auto|now rewrite IHm with (J:=J)]. Qed.
Lemma literal w (s:site w) flag m i n j :
 read s(binary flag(Spine.term m i)(Spine.term n j))=
 Named.atom(store s)(Atoms.cell flag m(names s i)n(names s j)(next s)).
Proof.
 unfold read,binary,Atoms.cell;destruct flag;cbn [Frame.L.interpret Theories.mem];
 rewrite Spine.read;f_equal;apply path_ext;intros;apply Spine.read.
Qed.
Definition agrees {w}(s t:site w)p q:=iff(read s p)(read t q).
Lemma agree_move {w J}(f:move w J)s t p q:
 frename(ren f)(agrees s t p q)=agrees(moved f s)(moved f t)p q.
Proof. unfold agrees,iff;cbn [frename];now rewrite !read_move. Qed.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp d a := (implication_elim _ _ _ _ d a).
Lemma join {n} G (A B C:formula n) (ac:derives G(iff A C))(bc:derives G(iff B C)):derives G(iff A B).
Proof. apply conjunction_intro;apply implication_intro;
 [exact(mp(FiniteFold.under _ _ _ (rhs bc))(mp(FiniteFold.under _ _ _ (lhs ac))(FiniteFold.here_rule _ _)))|
  exact(mp(FiniteFold.under _ _ _ (rhs ac))(mp(FiniteFold.under _ _ _ (lhs bc))(FiniteFold.here_rule _ _)))]. Qed.
Lemma selected w(s t:site w)sigma flag m i n j x y
 (laws:Graph.valid w)(c:connects s t sigma)
 (px:Trace.path w m(value s i)x)(py:Trace.path w n(value s j)y):
 let p:=binary flag(Spine.term m i)(Spine.term n j) in
 proves w(agrees s t p (H.subst sigma p)).
Proof.
 cbn zeta;unfold agrees.
 destruct(c i)as[a[u[ha pu]]],(c j)as[b[v[hb pv]]].
 rewrite subst_binary,(term_sub m i sigma a u ha),(term_sub n j sigma b v hb),!literal.
 eapply join.
 - exact(Atoms.agree w(store s)flag m(names s i)n(names s j)(next s)x y
    (frame s)(fresh s i)(fresh s j)laws(fit s i)(fit s j)px py).
 - exact(Atoms.agree w(store t)flag (a+m)(names t u)(b+n)(names t v)(next t)x y
    (frame t)(fresh t u)(fresh t v)laws(fit t u)(fit t v)
    (compose a m w _ _ _ pu px)(compose b n w _ _ _ pv py)).
Qed.
Theorem run w (s t:site w)sigma flag u v (wu:Theories.term_wf Theories.TH u=true)
 (wv:Theories.term_wf Theories.TH v=true)(laws:Graph.valid w)(c:connects s t sigma):
 proves w(agrees s t(binary flag u v)(H.subst sigma(binary flag u v))).
Proof.
 destruct(Spine.classified _ wu)as[m[i ->]],(Spine.classified _ wv)as[n[j ->]].
 apply(Trace.choose m w (value s i) _ laws(fit s i));intros J f x small px.
 rewrite agree_move.
 apply(Trace.choose n J (value(moved f s)j) _ (Graph.moved f laws)(fit(moved f s)j)).
 intros K g y ok py;rewrite agree_move.
 exact(selected K (moved g(moved f s))(moved g(moved f t))sigma flag m i n j
  (trename(ren g)x)y (Graph.moved g(Graph.moved f laws))(connects_move g _ _ _ (connects_move f _ _ _ c))
  (Trace.move m _ _ g _ _ px)py).
Qed.
Print Assumptions run.
