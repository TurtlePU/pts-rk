(** Pay the literal principal application and its single classifier
    conversion from the old application key, in the scheduled bank. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptHitCommon Require Edge.
From ManuscriptReachSetup Require Models.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedReturn Require AtApplication Schedule Judgment Payment Site.
From ManuscriptOuterRetained Require Site Application Prices.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Definition fee e a:=Double.ceiling(Payment.written(AtApplication.pool e a)).
Theorem install G e a t W R V H T l r ep (site:Site.input G e a t)
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (cut:derives G(fact R(Succ W)Substitute[Zero;t 4;a 6;T]))
 (cl:derives G(Edge.code V H(a 0)T l))(cr:derives G(Edge.code V H(a 0)(a 14)r))
 (path:derives G(Edge.tree V H(a 0)ep l r))
 (tp:derives G(Le T(fee e a)))(yp:derives G(Le(a 14)(fee e a)))(paid:derives G(Le ep(fee e a))):
 derives G(AtApplication.result e a (t 6)(t 7)).
Proof.
 eapply(Application.with_row G e a t W R T _ site raw cut);intros J f m U P S K src child.
 rewrite AtApplication.result_ren.
 pose(local:=Site.move G J f e a t m site).
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ six)as eqs;rewrite TypingViews.model_ren in eqs.
 pose proof(m _ cl)as left;pose proof(m _ cr)as right;pose proof(m _ path)as edge;
   unfold Edge.code in left,right;unfold Edge.tree in edge;rewrite fact_rename in left,right,edge.
 pose(ee:=act f e);pose(aa:=act f a);pose(tt:=act f t).
 assert(prices:Install.fit J(fee ee aa)[rn f T;aa 14;Application.key aa tt;rn f ep]).
 { repeat apply Conversion.cons_fit;first[exact(m _ tp)|exact(m _ yp)|exact(Prices.written J ee aa tt local)|exact(m _ paid)|apply Conversion.nil_fit]. }
 pose(head:=and_left _ _ _ child).
 pose(visible:=Prices.visible J ee aa tt local U P U S _ _ (Models.raw src)(Models.six src) head).
 pose(out:=Schedule.install J U P U S U K (rn f W)(rn f R)(rn f V)(rn f H)
   (ee 20)(ee 2)(ee 3)(ee 6)(ee 7)(ee 8)(ee 9)
   (aa 0)(aa 1)(aa 2)(Application.key aa tt)(tt 6)(tt 7)(rn f T)(aa 14)(aa 12)(rn f l)(rn f r)(rn f ep)
   (ee 20)(HitTyping.app_cert aa)(Payment.written(AtApplication.pool ee aa))
   src old eqs(ManuscriptPricedReturn.Site.destination _ _(Site.models local))
   (ManuscriptPricedReturn.Site.rooms _ _(Site.funding local)) child left right edge(reflexive _ _)
   (Prices.old_fit J ee aa tt local)visible prices(Payment.account _ _ _ _ _ _ _ _ _ _)).
 exact(Judgment.put _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(and_left _ _ _ out)(and_right _ _ _ out)).
Qed.
Print Assumptions install.
