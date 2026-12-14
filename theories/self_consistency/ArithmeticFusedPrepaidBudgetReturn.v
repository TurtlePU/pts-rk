(** Observe the body computed by a captured call before forgetting its
    subject and classifier replacements.  The outgoing lambda origin and
    the residual observation refer to the same pair of output codes. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedPrepaidRows ArithmeticFusedPrepaidRowsLeaves
 ArithmeticFusedFutureEntry ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticFusedTerminalProductGrades ArithmeticFusedResidualObservation ArithmeticFusedInsertionPaths.
Module ArithmeticFusedPrepaidBudgetReturn.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module R:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module S:=ArithmeticFusedCapturedSlotOriginReturn.ArithmeticFusedCapturedSlotOriginReturn.
Local Abbreviation K:=R.worker.
Local Abbreviation J p:=(ArithmeticFusedFutureEntry.readout (R.core p)).
Local Abbreviation wc p e:=(R.world p e).
Local Abbreviation slots p e g:=(ArithmeticFusedCapturedSlots.slots (K p) (J p) (wc p e) (R.seed p) g).
Local Abbreviation valid p e g n D y V:=(ArithmeticFusedResidualObservation.validity (wc p e) (R.seed p) g
 (ArithmeticFusedInsertionPaths.node Zero n D y V)).
Local Abbreviation var a:=(ArithmeticCheckerProgram.unary StructuralCodes.TVar a).
Local Abbreviation ret O J0 p PS QS e m q tick high k C n D E t A b r y V:=
 (S.returned O (K p) J0 PS QS (wc p e) m q tick (R.seed p) high k C n D E t A b r y V).
Local Abbreviation original O J0 p PS QS e m q tick high cap k C n D E t A b r:=
 (S.answer O (K p) J0 PS QS (wc p e) m q tick (R.seed p) high cap k C n D E t A b r).
Definition point O J0 p PS QS e m q tick high g k C n D E t A b r y V:=
 And (ret O J0 p PS QS e m q tick high k C n D E t A b r y V) (valid p e g n D y V).
Definition answer O J0 p PS QS e m q tick high g cap k C n D E t A b r:=exists_block 2 cap
 (point (ArithmeticHereditaryNormalSetup.up_parameters 2 O) (ArithmeticHereditaryNormalSetup.up_parameters 2 J0) (R.map (rename_term (fun i=>2+i)) p)
   (ArithmeticTypingOffsetParameters.up_parameters 2 PS) (ArithmeticTypingOffsetParameters.up_parameters 2 QS)
   (up 2 e) (up 2 m) (up 2 q) (up 2 tick) (up 2 high) (up 2 g) (up 2 k) (up 2 C) (up 2 n)
   (up 2 D) (up 2 E) (up 2 t) (up 2 A) (up 2 b) (up 2 r) (Var 1) (Var 0)).
Local Ltac field h:=first [exact h | exact (and_left _ _ _ h) | let t:=constr:(and_right _ _ _ h) in field t].

Definition observe G O J0 p PS QS e m q tick high g k C n D E t A b r y V
 (norm_bound:ArithmeticHereditaryNormalSetup.normal_bound J0=ArithmeticHereditaryNormalSetup.normal_bound (J p))
 (norm_table:ArithmeticHereditaryNormalSetup.normal_table J0=ArithmeticHereditaryNormalSetup.normal_table (J p))
 (available:derives G (slots p e high n D E)) (room:derives G (Le g high))
 (body:derives G (R.spec p e g t A))
 (out:derives G (ret O J0 p PS QS e m q tick high k C n D E t A b r y V)):
 derives G (point O J0 p PS QS e m q tick high g k C n D E t A b r y V).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ out)))) as computed.
 apply and_intro;[exact out|].
 eapply ArithmeticFusedPrepaidRowsLeaves.use;[exact body|eapply ArithmeticFusedTerminalProductGrades.slots;[exact room|exact available]|field computed|field computed|].
 unfold ArithmeticTypedEnvironmentSyntax.typing;rewrite <-norm_bound,<-norm_table;field computed.
Defined.
Definition returned G O J0 p PS QS e m q tick high g cap k C n D E t A b r
 (norm_bound:ArithmeticHereditaryNormalSetup.normal_bound J0=ArithmeticHereditaryNormalSetup.normal_bound (J p))
 (norm_table:ArithmeticHereditaryNormalSetup.normal_table J0=ArithmeticHereditaryNormalSetup.normal_table (J p))
 (available:derives G (slots p e high n D E)) (room:derives G (Le g high))
 (body:derives G (R.spec p e g t A)) (out:derives G (original O J0 p PS QS e m q tick high cap k C n D E t A b r)):
 derives G (answer O J0 p PS QS e m q tick high g cap k C n D E t A b r).
Proof.
 pose proof (push 2 cap G _ available) as ss;unfold raise in ss;rewrite ArithmeticFusedCapturedSlots.slots_ren in ss.
 pose proof (push 2 cap G _ room) as gg.
 pose proof (push 2 cap G _ body) as bb;unfold raise in bb;rewrite R.spec_ren in bb.
 unfold answer;eapply ArithmeticBoundedBlockMapping.map_block;[|exact out].
 apply observe;[| |apply under;exact ss|apply under;exact gg|apply under;exact bb|apply here].
 - change (up 2 (ArithmeticHereditaryNormalSetup.normal_bound J0)=up 2 (ArithmeticHereditaryNormalSetup.normal_bound (J p)));rewrite norm_bound;reflexivity.
 - change (up 2 (ArithmeticHereditaryNormalSetup.normal_table J0)=up 2 (ArithmeticHereditaryNormalSetup.normal_table (J p)));rewrite norm_table;reflexivity.
Defined.
Definition variable G O J0 p PS QS e m q tick high g cap k C n D E a A b r
 (model:derives G (ArithmeticHereditaryNormalSetup.conditions (K p)))
 (norm_bound:ArithmeticHereditaryNormalSetup.normal_bound J0=ArithmeticHereditaryNormalSetup.normal_bound (J p))
 (norm_table:ArithmeticHereditaryNormalSetup.normal_table J0=ArithmeticHereditaryNormalSetup.normal_table (J p))
 (available:derives G (slots p e high n D E)) (room:derives G (Le g high))
 (out:derives G (original O J0 p PS QS e m q tick high cap k C n D E (var a) A b r)):
 derives G (answer O J0 p PS QS e m q tick high g cap k C n D E (var a) A b r).
Proof. eapply returned;[exact norm_bound|exact norm_table|exact available|exact room|apply ArithmeticFusedPrepaidRowsLeaves.variable,model|exact out]. Defined.
End ArithmeticFusedPrepaidBudgetReturn.
Print Assumptions ArithmeticFusedPrepaidBudgetReturn.returned.
Print Assumptions ArithmeticFusedPrepaidBudgetReturn.variable.
