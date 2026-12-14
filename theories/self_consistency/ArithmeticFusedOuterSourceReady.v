(** Read the root typing data of the actual positive-lambda source rules. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaSelection ArithmeticSourceBinderOffsets ArithmeticSourceApplicationObservations
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticSourceApplicationSelection ArithmeticTypedSourceParallelEntries
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedSourceApplicationCases ArithmeticTypedSingleSetup ArithmeticFusedOuterRootIdentity ArithmeticFusedOuterSourceRows ArithmeticSingleModelSelection ArithmeticTypedSingleModelLimits ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterSourceReady.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rn:=rename_term.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Local Ltac nested a:=first [field a|let x:=constr:(and_left _ _ _ a) in field x|let y:=constr:(and_right _ _ _ a) in nested y].
Local Abbreviation rows:=ArithmeticFusedOuterSourceRows.rows.
Definition root G H n D A u a av t B c (ready:derives G (ArithmeticTypedSingleSetup.conditions H))
 (input:derives G (rows (ArithmeticTypedSingleSetup.source H) n D A u a av t B c)):
 derives G (ArithmeticFusedOuterRootIdentity.data H n D A u a av t B c).
Proof.
 pose (arg:=and_left _ _ _ input). unfold ArithmeticFusedOuterRootIdentity.data.
 repeat first [exact ready|field input|nested arg|apply and_intro].
Defined.
(** Open the concrete single-replacement models at the actual source table. *)
Definition choose G P n D A u a av t B c X
 (m:derives G (conditions P))(r:derives G (rows P n D A u a av t B c))
 (use:forall J f R V IR IV IT IU IA tags,ArithmeticFusedZeroFrameWitnesses.move G J f->
  derives J (ArithmeticFusedOuterRootIdentity.data
   (ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) R V IR IV IT IU IA tags)
   (rn f n)(rn f D)(rn f A)(rn f u)(rn f a)(rn f av)(rn f t)(rn f B)(rn f c))->
  derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P X m);intros J f R V IR IV IT IU IA tags move setup.
 apply (use J f R V IR IV IT IU IA tags move);apply root;[exact setup|].
 pose proof (move _ r) as moved;rewrite ArithmeticFusedOuterSourceRows.rows_ren in moved;exact moved.
Defined.
End ArithmeticFusedOuterSourceReady.
Print Assumptions ArithmeticFusedOuterSourceReady.root.
Print Assumptions ArithmeticFusedOuterSourceReady.choose.
