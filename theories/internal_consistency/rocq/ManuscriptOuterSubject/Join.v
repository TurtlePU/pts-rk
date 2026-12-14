(** Install both literal application erasures and the two contextual lifts
    back in the prescribed raw and six tables. *)
From ManuscriptPricedSubject Require Prefix Compact AtCut.
From ManuscriptHitSubject Require Window Join.
From ManuscriptHitFamilies Require Edges.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptCompactGuards Require Guards.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptUntaggedEquality Require StageAllocation.
From ManuscriptPassLabels Require Quotation.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation md W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).

Definition written V H n s t l r b:=
 And(erases V H n s l)(And(erases V H n t r)(Endpoint.answer V H n b l r)).
Lemma written_ren V H n s t l r b f:rename_formula f(written V H n s t l r b)=
 written(rn f V)(rn f H)(rn f n)(rn f s)(rn f t)(rn f l)(rn f r)(rn f b).
Proof. unfold written;cbn [rename_formula];rewrite !erases_ren,Endpoint.answer_ren;reflexivity. Qed.

Section Installation.
Variables (G:list formula)(W R V H n f u F U l r g v ef eu d h B:term).
Context (old:derives G(md W R))(ty:derives G(six V H W R))
 (op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n F g))(val':derives G(erases V H n U v))
 (left:derives G(SignedRows.row V H n ef l g))(right:derives G(SignedRows.row V H n eu r v))
 (r0:le G r(Q d))(g0:le G g(Q d))(ef0:le G ef(Q h))(eu0:le G eu(Q h))
 (wu:le G(Guards.width B)W)(wx:le G(Guards.width B)V)
 (dn:le G n B)(ds:le G(ap f u)B)(dt:le G(ap F U)B)(db:le G(Q(Prefix.height d h))B).

Lemma in_window z P K (frame:Window.frame G z V H W R P K)(D:le G d z)(H0:le G h z):
 derives G(written V H n(ap f u)(ap F U)(ap l r)(ap g v)(Q(Prefix.height d h))).
Proof.
 pose(orig:=Window.raw_model _ _ _ _ _ _ _ _ frame).
 pose(out:=Window.member _ _ _ _ _ _ _ _ frame 2 ltac:(lia)).
 pose(mid:=Window.member _ _ _ _ _ _ _ _ frame 1 ltac:(lia)).
 pose(code:=fun s y (price:le G s B)=>Guards.code G(Window.width z)(K 2)(Window.raw_width z)P W R V H B n s y
   orig out old ty wu wx dn price).
 pose(sc:=Edges.scoped G z V H W R (Window.raw_width z)P(Window.six_bound frame)(Window.raw_bound frame)
   old ty orig(ArithmeticTermTowerBounds.height_monotone 512 2112 ltac:(lia) G z)).
 apply and_intro;[apply(code _ _ ds);exact(Window.application _ _ _ _ _ _ _ _ frame _ _ _ _ _ op arg)|].
 apply and_intro;[apply(code _ _ dt);exact(Window.application _ _ _ _ _ _ _ _ frame _ _ _ _ _ fn val')|].
 apply(Compact.signed G(Window.raw_width z)P(it 2048 z)(K 1)W R V H B n _ _ _ orig mid old ty wu wx dn db).
 exact(Prefix.selected G z V H W R P K frame n l g r v ef eu d h D H0(sc _ _ _ arg)(sc _ _ _ fn)
   left right r0 g0 ef0 eu0).
Qed.
End Installation.
Section Allocation.
Variables (G:list formula)(W R V H n f u F U l r g v ef eu d h B:term).
Context (old:derives G(md W R))(ty:derives G(six V H W R))
 (op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n F g))(val':derives G(erases V H n U v))
 (left:derives G(SignedRows.row V H n ef l g))(right:derives G(SignedRows.row V H n eu r v))
 (r0:le G r(Q d))(g0:le G g(Q d))(ef0:le G ef(Q h))(eu0:le G eu(Q h))
 (wu:le G(Guards.width B)W)(wx:le G(Guards.width B)V)
 (dn:le G n B)(ds:le G(ap f u)B)(dt:le G(ap F U)B)(db:le G(Q(Prefix.height d h))B).

Theorem construct:derives G(written V H n(ap f u)(ap F U)(ap l r)(ap g v)(Q(Prefix.height d h))).
Proof.
 pose(z:=Quotation.sum[W;V;d;h]);pose(fit:=fun i=>Quotation.inside G[W;V;d;h]i).
 eapply(StageAllocation.open_at G z 2112 3 Window.levels);intros J j m A L group.
 rewrite written_ren,!ArithmeticBinaryConstructors.binary_rename.
 assert(frame:Window.frame J(rn j z)(rn j V)(rn j H)(rn j W)(rn j R)A L).
 { constructor;[exact(m _ (fit 1))|exact(m _ (fit 0))|AtCut.original m old|AtCut.joint m ty|exact group]. }
 (* Instantiate the window lemma on the renamed inputs. *)
 eapply(in_window J(rn j W)(rn j R)(rn j V)(rn j H)(rn j n)(rn j f)(rn j u)(rn j F)(rn j U)
  (rn j l)(rn j r)(rn j g)(rn j v)(rn j ef)(rn j eu)(rn j d)(rn j h)(rn j B));
 first[exact frame|exact(Window.source frame)|exact(Window.joint frame)|Join.carried m op|Join.carried m arg|
 Join.carried m fn|Join.carried m val'|Join.carried m left|Join.carried m right|AtCut.capacity m wu|AtCut.capacity m wx|
 exact(m _ r0)|exact(m _ g0)|exact(m _ ef0)|exact(m _ eu0)|exact(m _ dn)|AtCut.appl m ds|AtCut.appl m dt|
 exact(m _ db)|exact(m _ (fit 2))|exact(m _ (fit 3))].
Qed.
End Allocation.
Print Assumptions construct.
