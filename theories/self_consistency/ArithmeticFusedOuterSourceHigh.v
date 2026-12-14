(** Only lambda operands of classifier grade at least two remain at the
    two original source gates. The low branch uses the checked rank-one root. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDiscreteOrder
 ArithmeticSourceLocations ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSourceLambdaGrades ArithmeticSourceBetaLeafCases
 ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection ArithmeticTypedSourceParallelEntries ArithmeticSourceTypedEndpoint
 ArithmeticGuardedBetaCases ArithmeticGuardedSourceCut ArithmeticFusedOuterSourceOne ArithmeticCutCheckerTrace.
Module ArithmeticFusedOuterSourceHigh.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one).
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation beta_obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app_obs:=ArithmeticSourceApplicationObservations.observations. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target. Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation evidence:=ArithmeticSourceLambdaGrades.evidence.
Definition beta_above_one:=forall G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body,
 beta_obs G e a b c r d i k w p wa wc wt wx v q j h u z->derives G (Eq (wt 7)(binary (tag shape) left right))->
 derives G (Eq (wx 7)(binary TLam A body))->
 evidence G (at_model w)(p 2)(p 3)(wa 7)(p 11)(p 12) A body
 (Imp (Le two (p 12))(typed (at_model b)(p 2)(p 3)u z(p 13))).
Definition application_above_one:=forall G b e mid stop r d h C p w s mode v q j k u z shape left right A body,
 app_obs G b e mid stop r d h C p w s mode v q j k u z->derives G (Eq (sub mode w)(binary (tag shape) left right))->
 derives G (Eq (w 2)(binary TLam A body))->
 evidence G (at_model mid)(p 0)(p 1)(w 10)(w 14)(w 15) A body
 (Imp (Le two (w 15))(target mode (at_model stop) p w u z)).
Definition beta (high:beta_above_one):ArithmeticGuardedBetaCases.remaining.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose (later:=high G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rename_term f (p 12)) one)| |eapply imp_elim;[apply under;exact later|apply here]].
 rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (m:=fun Y (s:derives G Y)=>under _ (Le (rename_term f (p 12)) one) _ (move _ s)).
 pose (o:=ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs).
 exact (ArithmeticFusedOuterSourceOne.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo hi o (under _ _ _ mx) (here _ _)).
Defined.
Definition application (high:application_above_one):ArithmeticGuardedSourceCut.remaining.
Proof.
 intros G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin.
 pose (later:=high G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 move obsX ready frame et mx origin).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rename_term f (w 15)) one)| |eapply imp_elim;[apply under;exact later|apply here]].
 rewrite ArithmeticSourceApplicationObservations.target_ren,at_model_rename.
 pose (m:=fun Y (s0:derives G Y)=>under _ (Le (rename_term f (w 15)) one) _ (move _ s0)).
 pose (o:=ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs).
 exact (ArithmeticFusedOuterSourceOne.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo hi o (under _ _ _ mx) (here _ _)).
Defined.
Theorem derive (a:application_above_one)(b:beta_above_one):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (ArithmeticGuardedSourceCut.derive (application a)(beta b)). Qed.
End ArithmeticFusedOuterSourceHigh.
Print Assumptions ArithmeticFusedOuterSourceHigh.derive.
