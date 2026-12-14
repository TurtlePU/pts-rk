(** Publish both measured source rows on one tagger. Their keys remain the
    actual operand and family proofs at the physical application. *)
From Stdlib Require Import List.
From ManuscriptFullCutFunding Require Stage.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptFullCutWalk Require Site.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFormationGraph Require CutCodomain CutBranches CutCredit.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptShiftSchema Require Models.
From ManuscriptLookupFull Require Rows.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax ArithmeticFormulaActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition operand (e:env)u lu:=Rows.rows(e 1)(e 2)(e 3)(e 4)(Stage.arg e)(e 9)(e 9)(e 9)(e 21)u lu.
Definition family (e:env)p c h b lb:=Rows.rows(e 1)(e 2)(e 3)(e 4)(CutCodomain.old e)p c h(e 21)b lb.
Lemma move G J f e c h y n g (m:mv G J f)(s:Stage.site G e c h y n g):
 Stage.site J(act f e)(rn f c)(rn f h)(rn f y)(rn f n)(rn f g).
Proof.
 destruct s as [base active obs arg hd old heights sub fee nums]. constructor.
 - rewrite <-CutBranches.setup_ren;apply m,base.
 - rewrite <-ManuscriptFullCutWalk.Site.ambient_ren;apply m,active.
 - pose proof(m _ obs)as x;rewrite ArithmeticFormulaActions.rename_subst_formula in x;exact x.
 - pose proof(m _ arg)as x;rewrite fact_rename in x;cbn [map]in x;unfold Stage.arg in x;rewrite ArithmeticTypedSourceTreeViews.tj_rename in x;exact x.
 - pose proof(m _ hd)as x;unfold Depth.tree in x;rewrite DepthView.row_ren in x;exact x.
 - pose proof(m _ old)as x;rewrite fact_rename in x;cbn [map]in x;rewrite CutCodomain.old_ren in x;exact x.
 - pose proof(m _ heights)as x;unfold Depth.tree in x;rewrite DepthView.row_ren in x;exact x.
 - pose proof(m _ sub)as x;rewrite fact_rename in x;exact x.
 - exact(m _ fee).
 - pose proof(m _ nums)as x;unfold Original.data in x;cbn[rename_formula]in x;rewrite !fact_rename in x;exact x.
Qed.
Definition tagger G e c h y n g (s:Stage.site G e c h y n g):derives G(Rows.tags(e 1)(e 21)).
Proof. pose proof(Stage.tables _ _ _ _ _ _ _ s)as obs;rewrite ManuscriptFullCutObserver.Tables.applied in obs.
 exact(Models.original _ _ (ManuscriptFullCutObserver.Tables.weak _ _ obs)). Defined.
Definition use G e p c h y n g Z:=forall J f,mv G J f->forall u lu b lb,
 Stage.site J(act f e)(rn f c)(rn f h)(rn f y)(rn f n)(rn f g)->
 derives J(operand(act f e)u lu)->derives J(family(act f e)(rn f p)(rn f c)(rn f h)b lb)->
 derives J(rename_formula f Z).

Theorem from_site G e p c h y n g Z (s:Stage.site G e c h y n g)(below:le G h p)
 (go:use G e p c h y n g Z):derives G Z.
Proof.
 pose(orig:=and_left _ _ _(and_right _ _ _(Stage.setup _ _ _ _ _ _ _ s))).
 pose(K:=tagger _ _ _ _ _ _ _ s).
 pose(arg:=TagInduction.typing _ _ _ _ _ _ _ _ _ orig K(Stage.donor _ _ _ _ _ _ _ s)).
 pose(body:=TagInduction.typing _ _ _ _ _ _ _ _ _ orig K(Stage.family _ _ _ _ _ _ _ s)).
 eapply(TagPackets.open_packet _ _ _ _ _ arg);intros J f m u lu [tag paid marks].
 pose proof(m _ body)as packet;rewrite TagPackets.packet_ren in packet.
 eapply(TagPackets.open_packet _ _ _ _ _ packet);intros I l ml b lb [B pb pm].
 set(v:=fun i=>l(f i)).
 assert(both:mv G I v)by(intros A proof;unfold v;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(ml _ (m _ proof))).
 pose(src:=move _ _ _ _ _ _ _ _ _ both s).
 pose(tags:=tagger _ _ _ _ _ _ _ src).
 assert(first_tag:derives J(TagPackets.ready_formula(rn f(e 1))(rn f(e 21))(rn f(e 9))u lu))
  by exact(and_intro _ _ _ tag(and_intro _ _ _ paid marks)).
 pose proof(ml _ first_tag)as a;rewrite TagPackets.formula_ren,!ArithmeticEquality.rename_term_comp in a.
 assert(last_tag:derives I(TagPackets.ready_formula(rn l(rn f(e 1)))(rn l(rn f(e 21)))(rn l(rn f c))b lb))
  by exact(and_intro _ _ _ B(and_intro _ _ _ pb pm)).
 rewrite !ArithmeticEquality.rename_term_comp in last_tag.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I v both(rn l u)(rn l lu)b lb src).
 - exact(and_intro _ _ _ (and_intro _ _ _(Stage.donor _ _ _ _ _ _ _ src)
     (and_intro _ _ _(Stage.donor_height _ _ _ _ _ _ _ src)(reflexive _ _)))(and_intro _ _ _ tags a)).
 - exact(and_intro _ _ _ (and_intro _ _ _(Stage.family _ _ _ _ _ _ _ src)
     (and_intro _ _ _(Stage.measured _ _ _ _ _ _ _ src)(both _ below)))(and_intro _ _ _ tags last_tag)).
Qed.
Print Assumptions from_site.
