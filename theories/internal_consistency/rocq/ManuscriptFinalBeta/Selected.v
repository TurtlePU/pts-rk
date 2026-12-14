(** Erase the two chosen typings on one privately allocated compact six
    checker before writing the literal beta step on the receiving digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBeta Require AtPorts Paid.
From ManuscriptAnnotatedRefl Require Endpoint.
From ManuscriptFinalConv Require Evidence.
From ManuscriptErasureLifting Require Donor.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptComparisonCases Require MeasuredPair.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptShiftChoice Require Grade.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation cut F O u b y:=(fact O(Succ F)Substitute[Zero;u;b;y]).
Lemma red_ren A b u f:rn f(red A b u)=red(rn f A)(rn f b)(rn f u).
Proof. unfold red;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem write G F O W R H U P X K z n A t u left y
 (observer:derives G(raw F O))(old:derives G(raw W R))(joint:derives G(six W H W R))
 (dest:derives G(raw U P))(recv:derives G(six X K U P))(fee:le G(Paid.limit W)z)(uw:le G z U)(xw:le G z X)
 (shape:derives G(Eq left(red A t u)))(full:derives G(cut F O u t y))
 (lhs:derives G(Evidence.packet W H W n left left))(rhs:derives G(Evidence.packet W H W n y y)):
 derives G(Evidence.packet X K z n left y).
Proof.
 eapply(Evidence.read _ _ _ _ _ _ _ _ lhs);intros J f m s ss es lhs_rows.
 pose proof(m _ rhs)as second;rewrite Evidence.moved in second.
 eapply(Evidence.read _ _ _ _ _ _ _ _ second);intros I g more r rr er rhs_rows.
 pose(v:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ (and_left _ _ _ lhs_rows))as L;rewrite fact_rename in L.
 cbn [map rename_term]in L;rewrite !ArithmeticEquality.rename_term_comp in L.
 pose proof(and_left _ _ _ rhs_rows)as Y;rewrite !ArithmeticEquality.rename_term_comp in Y.
 pose proof(both _ observer)as src;pose proof(both _ old)as bank;pose proof(both _ dest)as out;rewrite model_rename in src,bank,out.
 pose proof(both _ joint)as M;pose proof(both _ recv)as N;rewrite TypingViews.model_ren in M,N.
 pose proof(both _ full)as c;rewrite fact_rename in c.
 pose proof(both _ shape)as eq;cbn [rename_formula]in eq;rewrite red_ren in eq.
 pose(pr:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq L).
 pose proof(both _ fee)as paid;cbn [rename_formula]in paid;unfold Paid.limit in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 pose(res:=AtPorts.signed I _ _ _ _ _ _ _ _ _ _ (rn v W)(rn v z)_ _ _ _ _ _ _ src bank M out N
    (reflexive _ _)(reflexive _ _)paid(both _ uw)(both _ xw)c pr Y).
 rewrite ArithmeticDomainSyntax.rename_formula_comp,Evidence.moved.
 eapply(Evidence.read _ _ _ _ _ _ _ _ res);intros B h move p q e rows;rewrite Evidence.moved.
 pose proof(move _ eq)as same;cbn [rename_formula]in same.
 exact(Evidence.put _ _ _ _ _ _ _ _ _ _
   (ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ same)(and_left _ _ _ rows))
   (and_left _ _ _(and_right _ _ _ rows))(and_left _ _ _(and_right _ _ _(and_right _ _ _ rows)))
   (and_right _ _ _(and_right _ _ _(and_right _ _ _ rows)))).
Qed.
Theorem at_cut G t tags d C l r left y A b u n U P X K z
 (world:Agreement.trace G t tags)(num:derives G(fact(t 1)(Succ(t 0))Natural[d;n]))
 (lhs:Agreement.occurrence G t tags d C l left)(rhs:Agreement.occurrence G t tags d C r y)
 (dest:derives G(raw U P))(recv:derives G(six X K U P))(fee:le G(it 2304(t 0))z)(uw:le G z U)(xw:le G z X)
 (shape:derives G(Eq left(red A b u)))(full:derives G(cut(t 0)(t 1)u b y)):
 derives G(Evidence.packet X K z n left y).
Proof.
 pose(root:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 eapply(ManuscriptErasureLifting.Donor.aux G(it 1280(t 0)));intros J f m R H source model.
 rewrite ArithmeticTermTowerBounds.iterate_rename in source,model. rewrite Evidence.moved.
 pose(tr:=Grade.trace_move _ _ _ _ _ m world).
 pose proof(m _ num)as dn;pose proof(m _ full)as cut0;rewrite fact_rename in dn,cut0.
 pose proof(m _ root)as src;pose proof(m _ dest)as dst;rewrite model_rename in src,dst.
 pose proof(m _ recv)as joint;rewrite TypingViews.model_ren in joint.
 pose proof(m _ shape)as eq;cbn [rename_formula]in eq;rewrite red_ren in eq.
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 set(W:=it 1280(rn f(t 0))).
 assert(refl:forall s x,Agreement.occurrence J(act f t)(rn f tags)(rn f d)(rn f C)s x -> derives J(Evidence.packet W H W(rn f n)x x)).
 { intros s x occ;destruct occ as [p T marks h row tag _ _].
   exact(Endpoint.from_tag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src(Agreement.tagger _ _ _ tr)row dn tag(eq_reflexivity _ _)
    source model(reflexive _ _)(reflexive _ _)(reflexive _ _)). }
 assert(limit:le J(Paid.limit W)(rn f z))by(unfold Paid.limit,W;rewrite <-ArithmeticTermTowerBounds.iterate_add;exact paid).
 apply(write J _ _ W R H _ _ _ _ _ _ _ _ _ _ _ src source model dst joint limit (m _ uw)(m _ xw)eq cut0).
 - apply(refl _ _ (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m lhs)).
 - apply(refl _ _ (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m rhs)).
Qed.
Print Assumptions at_cut.
