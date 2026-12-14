(** Read the root typing data of the actual positive-lambda source rules. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaSelection ArithmeticSourceBinderOffsets ArithmeticSourceApplicationObservations
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticSourceApplicationSelection ArithmeticTypedSourceParallelEntries
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedSourceApplicationCases ArithmeticTypedSingleSetup.
Module ArithmeticFusedOuterSourceRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rn:=rename_term.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Local Ltac nested a:=first [field a|let x:=constr:(and_left _ _ _ a) in field x|let y:=constr:(and_right _ _ _ a) in nested y].
Definition rows P n D A u a av t B c:=And (ArithmeticSourceBinderOffsets.input P n D u A a av)
 (And (Le av one) (And (typing P (Succ n) (ext D A) t B)
 (And (nf P (Succ n) t) (And (typing P (Succ n) (ext D A) B (sort c)) (nf P (Succ n) B))))).
Lemma rows_ren P n D A u a av t B c i:rename_formula i (rows P n D A u a av t B c)=
 rows (rename_parameters i P)(rn i n)(rn i D)(rn i A)(rn i u)(rn i a)(rn i av)(rn i t)(rn i B)(rn i c).
Proof. unfold rows;cbn [rename_formula];rewrite ArithmeticSourceBinderOffsets.input_ren,!typing_rename,
 !ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (o:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (grade:derives G (Le (p 12) one)):derives G (rows (at_model w)(p 2)(p 3)(wa 7)(wx 7)(p 11)(p 12)(wt 7)(wc 7)(p 13)).
Proof.
 pose (arg:=ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 pose (room:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 pose (m:=ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ room).
 destruct o as [[tr oo bg rr da dc dt dx] g digit fr su co].
 pose (cod:=ArithmeticTypedSourceBetaFrame.at_sort G (at_model w) (Succ (p 2))(ext (p 3)(wa 7))(p 7)(p 13) wc m dc).
 pose (body:=ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m dt cod).
 unfold rows;apply and_intro;[exact arg|apply and_intro;[exact grade|]].
 repeat first [solve [eapply ArithmeticTypedSourceImages.typed;first [exact body|exact cod]]|
  solve [eapply ArithmeticTypedSourceImages.normal_value;first [exact body|exact cod]]|apply and_intro].
Defined.
Definition application G b e mid stop r d h C p w s v q j k u z
 (o:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s None v q j k u z)
 (grade:derives G (Le (w 15) one)):derives G (rows (at_model mid)(p 0)(p 1)(w 10)(w 2)(w 14)(w 15)(w 1)(w 11)(w 16)).
Proof.
 pose (arg:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o).
 destruct o as [base ch digit fr su co]. destruct base as [ce sg fund en rest head sb gr old].
 pose (m:=ArithmeticSourceApplicationSelection.input _ _ _ fund).
 pose (val:=ArithmeticTypedSourceParallelEntries.selected G (at_model mid) p w None m ch).
 pose (typed:=ArithmeticSourceApplicationObservations.source_type G (at_model mid) p w None m ch).
 pose (types:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ ch))))).
 unfold rows;apply and_intro;[exact arg|apply and_intro;[exact grade|]].
 repeat first [exact typed|field val|field types|apply and_intro].
Defined.
End ArithmeticFusedOuterSourceRows.
Print Assumptions ArithmeticFusedOuterSourceRows.beta.
Print Assumptions ArithmeticFusedOuterSourceRows.application.
