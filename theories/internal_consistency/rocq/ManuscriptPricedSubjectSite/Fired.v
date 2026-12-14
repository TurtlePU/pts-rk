(** Inspect the physical flag-one row in its own model. Its raw cut pays
    the target wire even before a typing certificate for that wire exists. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPricedSubject Require AtHit AtCut Result Body Prefix.
From ManuscriptHitSubject Require Join.
From ManuscriptPricedReturn Require Head.
From ManuscriptArithmeticPass Require Workspace DegreeProgram.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptCompactGuards Require Guards.
From ManuscriptPassCertificateCost Require Double.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation ap:=(binary TApp).
Theorem signed G W R V H Wg Pg S T degree F L U N x y B n f u l r g v ef eu d h
 (old:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (raw:derives G(model Wg Pg(Succ Wg)))(pass:derives G(DegreeProgram.table S Wg Pg T))
 (link:derives G(DegreeProgram.link S T degree F L U N x y(Succ Zero)))
 (op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n F g))(val':derives G(erases V H n U v))
 (left:derives G(SignedRows.row V H n ef l g))(right:derives G(SignedRows.row V H n eu r v))
 (r0:le G r(Q d))(g0:le G g(Q d))(v0:le G v(Q d))(ef0:le G ef(Q h))(eu0:le G eu(Q h))
 (wu:le G(Guards.width B)W)(wx:le G(Guards.width B)V)
 (dn:le G n B)(ds:le G(ap f u)B)(phys:le G Wg B)(db:le G(Prefix.output d h)B):
 derives G(Result.result V H n(ap f u)(ap l r)x(Prefix.output d h)).
Proof.
 eapply(Head.open_hit _ _ _ _ _ _ _ _ _ _ _ _ _ pass link).
 intros J j m A b ca cb hb head _ cut _.
 rewrite Result.result_ren,Body.output_ren,!ArithmeticBinaryConstructors.binary_rename.
 apply(AtHit.from_cut J(rn j W)(rn j R)(rn j V)(rn j H)(rn j Wg)(rn j Pg)
  (rn j W)(rn j R)(rn j V)(rn j H)(rn j B)(rn j n)(rn j f)(rn j u)(rn j F)A b(rn j U)(rn j x)
  (rn j l)(rn j r)(rn j g)(rn j v)(rn j ef)(rn j eu)(rn j d)(rn j h)).
 - AtCut.original m old.
 - AtCut.joint m six.
 - AtCut.original m raw.
 - AtCut.original m old.
 - AtCut.joint m six.
 - exact head.
 - Join.carried m op.
 - Join.carried m arg.
 - Join.carried m fn.
 - Join.carried m val'.
 - Join.carried m left.
 - Join.carried m right.
 - exact(m _ r0).
 - exact(m _ g0).
 - exact(m _ v0).
 - exact(m _ ef0).
 - exact(m _ eu0).
 - AtCut.capacity m wu.
 - AtCut.capacity m wx.
 - exact(m _ dn).
 - AtCut.appl m ds.
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 cut)(m _ phys)).
 - exact(m _ db).
 - exact cut.
Qed.
Print Assumptions signed.
