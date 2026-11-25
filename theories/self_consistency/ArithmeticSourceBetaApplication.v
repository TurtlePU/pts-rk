(** Literal application-body beta: choose the two child histories in the
    paid window and use either the retained application or the exposed
    contraction and the shorter remainder of each original observation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceBetaLeafCases
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceImages ArithmeticSourceBetaApplicationParts ArithmeticSelectedSourceHistories ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticApplicationResidualCases ArithmeticParallelPassBounds ArithmeticSourcePremiseInduction.
Module ArithmeticSourceBetaApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation capture:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition branches:=forall G e a b c r d i k w p wa wc wt wx v q j h u z f s q0 F A I K,
 obs G e a b c r d i k w p wa wc wt wx v q j h u z->derives G (Eq (wt 7)(app f s))->derives G (ready v q0)->
 derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I)->derives G (seen v q0 (p 2)(wa 7) s (wx 7)(p 12) A K)->
 (derives G (Imp (Eq u (app F A))(endpt (at_model b)(p 2)(p 3) u z (p 13))) *
  ArithmeticApplicationResidualCases.exposed G (shared v q)(shared v q0)(shared v q0)(p 2)(p 12) u F A
   (endpt (at_model b)(p 2)(p 3) u z (p 13)))%type.
Theorem application (work:branches) G e a b c r d i k w p wa wc wt wx v q j h u z f s (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(app f s))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose proof O as saved;destruct saved as [[tr orig bg rr da dc dt dx] gr D fr H C].
 assert (N:derives G (ArithmeticHereditaryNormalSyntax.normal (at_model w)(Succ (p 2))(wt 7))) by
 (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt).
 eapply (ArithmeticSourceBetaApplicationParts.with_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wt 7) f s);[exact O|exact N|exact E|].
 intros J g q0 F A I K m fresh hf ha;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose proof (ArithmeticSourceBetaLeafCases.lift G e a b c r d i k w p wa wc wt wx v q j h u z J g m O) as child.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 destruct (work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g s) q0 F A I K child eq fresh hf ha) as [rigid exposed].
 destruct child as [base guard digit frm whole codomain].
 pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fresh) as ready0.
 eapply ArithmeticApplicationResidualCases.analyze;
 [apply ArithmeticTypedSourceParallelContractum.shared_model;exact frm|exact ready0|exact ready0|exact eq|
 eapply and_right;exact whole|eapply and_right;exact hf|eapply and_right;exact ha|exact rigid|exact exposed].
Qed.
End ArithmeticSourceBetaApplication.
Print Assumptions ArithmeticSourceBetaApplication.application.
