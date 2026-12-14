(** Both actual histories of a source beta with any variable or sort as
    normalized body. Its index and outer declaration are selected internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSourceBetaSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceLocalSweeps ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories ArithmeticBoundedDigits
 ArithmeticSourcePremiseInduction ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceLocalWindows ArithmeticVariableIndexObservation ArithmeticSourceBetaOuterVariable
 ArithmeticSourceBetaSelectedVariable ArithmeticSourceBetaSort ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame ArithmeticSourceBinderTrip ArithmeticFactTransport.
Module ArithmeticSourceBetaLeafCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Record observations G (e:fs) a b c r d i k w (p wa wc wt wx:fs) v (q:fs) j h u z:=Obs {
 basis:ArithmeticSourceBetaSelection.basis G e a b c r d i k w p wa wc wt wx;
 guard:derives G (ArithmeticSourceBetaSelection.guard true e c p);
 digit:derives G (digitF (e 6)(e 5)(final w (p 12)) v);
 frame:derives G (ArithmeticParallelPassBounds.ready v q);
 subject:derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j);
 classifier:derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)}.
Definition lift G e a b c r d i k w p wa wc wt wx v q j h u z J f (m:ext G J f)
 (O:observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 observations J (act f e)(moved f a)(moved f b)(rn f c)(rn f r)(rn f d)(moved f i)(moved f k)(moved f w)
 (act f p)(act f wa)(act f wc)(act f wt)(act f wx)(rn f v)(act f q)(rn f j)(rn f h)(rn f u)(rn f z).
Proof.
 destruct O as [B g l F H C];constructor;[exact (ArithmeticSourceBetaSelection.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m B)|..].
 - pose proof (m _ g) as y;rewrite ArithmeticSourceBetaSelection.guard_ren in y;exact y.
 - pose proof (m _ l) as y;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedSourceLocalWindows.final_ren in y;exact y.
 - pose proof (m _ F) as y;rewrite ArithmeticParallelPassBounds.ready_rename in y;exact y.
 - pose proof (m _ H) as y;rewrite ArithmeticSelectedSourceHistories.seen_ren in y;exact y.
 - pose proof (m _ C) as y;rewrite ArithmeticSelectedSourceHistories.seen_ren in y;exact y.
Defined.
Local Ltac moveO G m O:=let z:=fresh "observed" in pose proof (lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as z; destruct z as [basis0 guard0 digit0 frame0 subj0 class0].
Local Ltac tag m E:=let y:=fresh in pose proof (m _ E) as y;cbn [rename_formula] in y;rewrite ArithmeticArgumentPruning.unary_rename in y;exact y.
Definition by_index G e a b c r d i k w p wa wc wt wx v q j h u z code ix (O:observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(var code))) (N:derives G (raw (at_model w) Natural [code;ix])):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply ArithmeticVariableIndexObservation.split;[exact N| |].
 - intros J f m nv;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename;moveO G m O.
   eapply (ArithmeticSourceBetaSelectedVariable.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f code) basis0);[exact frame0|tag m E|exact nv|exact subj0|exact class0].
 - intros J f k0 m nv;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename;moveO G m O.
   eapply (ArithmeticSourceBetaOuterVariable.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f code) k0 basis0);
   [exact digit0|exact frame0|tag m E|exact nv|exact guard0|exact subj0|exact class0].
Qed.
Theorem variable G e a b c r d i k w p wa wc wt wx v q j h u z code (O:observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(var code))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof O as Z;destruct Z as [[tr o bg rr da dc dt dx] g l F H C];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 assert (M:derives G (conditions (at_model w))) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G (at_model w) (Succ (p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 assert (T:derives G (typing (at_model w) (Succ (p 2))(extend (p 3)(wa 7))(var code)(wc 7))) by
 (eapply ArithmeticFactTransport.transport;[|eapply ArithmeticTypedSourceImages.typed;exact it];repeat first [split|exact E|exact tt|apply eq_reflexivity]).
 eapply ArithmeticVariableIndexObservation.observe;[exact M|exact T|];intros J f ix mv nv;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose proof (lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv O) as child.
 eapply (by_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f code) ix child);[tag mv E|exact nv].
Qed.
Definition universe G e a b c r d i k w p wa wc wt wx v q j h u z code (O:observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(srt code))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof. destruct O as [B g D F H C];exact (ArithmeticSourceBetaSort.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ code B D F E H C). Qed.
End ArithmeticSourceBetaLeafCases.
Print Assumptions ArithmeticSourceBetaLeafCases.variable.
Print Assumptions ArithmeticSourceBetaLeafCases.universe.
