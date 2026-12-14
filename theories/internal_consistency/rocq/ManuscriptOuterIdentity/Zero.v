(** On a zero-count pass both wires are unchanged. Retain the old typing
    key and select a reflexivity proof on its actual erasure. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticEquality ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews GradeInduction.
From ManuscriptPassLabels Require ZeroPass.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Recursion Settings.
From ManuscriptHitCommon Require Edge.
From ManuscriptApplicationMargin Require Allowance.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptDeletionSeed Require SeedTyping SeedRows.
From ManuscriptPricedSpine Require ProductPath.
From ManuscriptPricedErasure Require Erasure.
From ManuscriptOuterWalk Require Answer.
From ManuscriptOuterIdentity Require Storage Price.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation Q:=Double.ceiling.

Lemma from_erasure G e n D E old s marks T g x y count W R H z
 (M:derives G(HitTyping.models e))(F:derives G(RoundBudget.funding e))
 (pair:derives G(HitTyping.incoming e n D E old s marks T g))
 (pass:derives G(HitTyping.pass e s marks x y count))(same:derives G(Eq count Zero))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model W R(Succ W)H))
 (raw_room:derives G(Le(ArithmeticTermTowerBounds.iterate 512 W)(e 2)))
 (six_room:derives G(Le(ArithmeticTermTowerBounds.iterate 512 W)(e 6)))
 (code:derives G(erases W H n s z)):derives G(ManuscriptOuterWalk.Answer.result e n D E old s x y T g).
Proof.
 pose(out:=Storage.copy _ _ M _ _ _ _ _ _ _ _ pair).
 pose(table:=Settings.phy_pass _ _ M).
 pose(wires:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ table pass same).
 pose(typed:=ZeroPass.paired _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ table pass same out).
 pose(edge:=Storage.edge _ _ _ _ _ _ _ _ _ _ _ raw six(Settings.raw _ _ M)(Settings.dest_typing _ _ M)raw_room six_room code).
 pose(ss:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4(and_left _ _ _ pair))(Storage.incoming_width _ _ F)).
 pose(zp:=Erasure.bound _ _ _ _ _ _ _ _ (e 20) raw six code
   (transitive _ _ _ _ ss(ArithmeticTermTowerBounds.increasing 2 G(e 20)))).
 pose(floor:=Price.source_floor _ _ _ _ _ (Settings.old_labels _ _ M)(and_right _ _ _ pair)).
 apply(ManuscriptOuterWalk.Answer.put _ _ _ _ _ _ _ _ _ _ _ old z z(unary ERefl z)).
 apply and_intro;[exact typed|apply and_intro].
 - apply and_intro;[exact(and_left _ _ _ edge)|apply and_intro;[|exact(and_right _ _ _(and_right _ _ _ edge))]].
   eapply transport_input;[apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ wires)|exact(and_left _ _ _ edge)].
 - apply and_intro;[apply Allowance.input|].
   eapply transitive;[apply Double.join;[eapply transitive;[exact(ProductPath.erasure_floor _ _ _ _ _ _ _ _ six code)|]|];exact zp|].
   exact(Double.mono _ _ _ (Price.room G (e 20)old floor)).
Qed.

Theorem from_pass G e n D E old s marks T g x y count
 (M:derives G(HitTyping.models e))(F:derives G(RoundBudget.funding e))
 (pair:derives G(HitTyping.incoming e n D E old s marks T g))
 (pass:derives G(HitTyping.pass e s marks x y count))(same:derives G(Eq count Zero)):
 derives G(ManuscriptOuterWalk.Answer.result e n D E old s x y T g).
Proof.
 eapply(SeedTyping.from_typing G(e 12)(e 13)(e 10)(e 11)n D E old s T g _
   (Settings.old_raw _ _ M)(Settings.old_typing _ _ M)(and_left _ _ _ pair)).
 intros J f m P H z raw six size code. rewrite ManuscriptOuterWalk.Answer.result_ren.
 pose proof(m _ M)as mm;rewrite HitTyping.models_ren in mm.
 pose proof(m _ F)as ff;rewrite <-RoundBudget.fund_sub,ArithmeticFormulaActions.rename_subst_formula,RoundBudget.fund_sub in ff.
 pose proof(m _ pair)as pp;rewrite Recursion.incoming_ren in pp.
 pose proof(m _ pass)as hist;rewrite Recursion.pass_ren in hist.
 pose proof(m _ (Storage.raw_room _ _ F))as ur;cbn [rename_formula]in ur; rewrite ArithmeticTermTowerBounds.iterate_rename in ur.
 pose proof(m _ (Storage.six_room _ _ F))as vr;cbn [rename_formula]in vr; rewrite ArithmeticTermTowerBounds.iterate_rename in vr.
 exact(from_erasure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm ff pp hist (m _ same)raw six ur vr code).
Qed.
Print Assumptions from_pass.
