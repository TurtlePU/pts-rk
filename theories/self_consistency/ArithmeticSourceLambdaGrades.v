(** Read the replacement grades directly at the two literal source selections.
    The fixed observer carries the product prefix and the stamped lambda in
    the same declaration environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness
 ArithmeticSelectedStampSupply ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSourceBinderOffsets ArithmeticSourceLocations
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticOriginalLambdaArgument ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades
 ArithmeticMaximumFunctionality ArithmeticTypingShiftSetup ArithmeticPositiveBinderReplay ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceApplicationObservations
 ArithmeticSourceApplicationSelection.
Module ArithmeticSourceLambdaGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation args:=ArithmeticOriginalLambdaArgument.args.
Local Abbreviation act:=ArithmeticFreshProductGrades.ren.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation orig:=ArithmeticLambdaCallOrigin.origin.
Local Abbreviation actual:=ArithmeticSourceBinderOffsets.input.
Definition evidence G P n D T c cv A t Z:=forall J f X S1 C a i b j U V l h r z,ext G J f->
 obs X=rename_parameters f P->derives J (ready X)->derives J (frame S1 X)->
 derives J (Eq (rn f T)(pi (rn f A) C))->derives J (ArithmeticMaximumFunctionality.view (Succ i) j (rn f cv))->derives J (orig X (args (rn f n)(rn f D)(rn f A) C (rn f c)(rn f cv) a i b j)(rn f t) U V l h r z)->
 derives J (rename_formula f Z).
Definition at_tables G X S1 n D x T c cv A t Z (M:derives G (ready X))(F:derives G (frame S1 X))
 (I:derives G (actual (obs X) n D x T c cv))(E:derives G (Eq x (lam A t)))(go:evidence G (obs X) n D T c cv A t Z):derives G Z.
Proof.
 eapply (ArithmeticOriginalLambdaArgument.extract G X n D x T c cv A t);[exact M|exact I|exact E|].
 intros J f C a i b j m eq ty;pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (and_left _ _ _ ty) as stamped;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ stamped))) as comp.
 pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ (and_left _ _ _ mm)) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ comp)))) as mx.
 pose proof (m _ F) as ff;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ff.
 eapply (ArithmeticLambdaCallOrigin.initialize J (ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S1) (args (rn f n)(rn f D)(rn f A) C (rn f c)(rn f cv) a i b j)(rn f t));[exact mm|exact ff|exact ty|].
 intros K g U V l h r z v data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (v _ eq) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in e.
 pose proof (v _ mm) as m2;rewrite ArithmeticSelectedStampLeaves.ready_ren in m2.
 pose proof (v _ ff) as f2;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in f2.
 change (derives K (orig (ren g (ren f X)) (args (rn g(rn f n))(rn g(rn f D))(rn g(rn f A))(rn g C)(rn g(rn f c))(rn g(rn f cv))(rn g a)(rn g i)(rn g b)(rn g j))(rn g(rn f t)) U V l h r z)) in data;repeat rewrite ArithmeticEquality.rename_term_comp in data.
 eapply (go K (fun k=>g(f k)) (ren g (ren f X))(ArithmeticTypingShiftSetup.rename_parameters g (ArithmeticTypingShiftSetup.rename_parameters f S1))
 (rn g C)(rn g a)(rn g i)(rn g b)(rn g j) U V l h r z (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v));[rewrite ren_comp;reflexivity|exact m2|exact f2|exact e|pose proof (v _ mx) as vv;rewrite ArithmeticMaximumFunctionality.view_rename in vv;change (derives K (ArithmeticMaximumFunctionality.view (Succ(rn g i))(rn g j)(rn g(rn f cv)))) in vv;rewrite ArithmeticEquality.rename_term_comp in vv;exact vv|exact data].
Qed.
Theorem supply G P n D x T c cv A t Z (M:derives G (conditions P))
 (I:derives G (actual P n D x T c cv))(E:derives G (Eq x (lam A t)))(go:evidence G P n D T c cv A t Z):derives G Z.
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G P);[exact M|];intros J f S1 F Z0 V H m Y mm ff sp tables;subst Y.
 pose proof (m _ I) as ii;rewrite ArithmeticSourceBinderOffsets.input_ren in ii.
 pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
 eapply (at_tables J (Settings (rename_parameters f P) F Z0 V H) S1);[exact mm|exact ff|exact ii|exact ee|].
 intros K g X S2 C a i b j U W l h r z v def m2 fr e mx data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 cbn [obs] in def;rewrite ArithmeticPositiveBinderReplay.parameters_comp in def;repeat rewrite ArithmeticEquality.rename_term_comp in e;repeat rewrite ArithmeticEquality.rename_term_comp in data;repeat rewrite ArithmeticEquality.rename_term_comp in mx.
 exact (go _ _ X S2 C a i b j U W l h r z (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v) def m2 fr e mx data).
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z A t Z
 (O:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wx 7)(lam A t)))
 (go:evidence G (at_model w)(p 2)(p 3)(wa 7)(p 11)(p 12) A t Z):derives G Z.
Proof. eapply supply;[eapply ArithmeticSourceBetaCommonRoom.source_model;eapply ArithmeticSourceBetaCommonRoom.available;exact O|eapply ArithmeticSourceBinderOffsets.beta_input;exact O|exact E|exact go]. Qed.
Theorem application G b e mid stop r d h C p w s mode v q j k u z A t Z
 (O:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)(E:derives G (Eq (w 2)(lam A t)))
 (go:evidence G (at_model mid)(p 0)(p 1)(w 10)(w 14)(w 15) A t Z):derives G Z.
Proof. eapply supply;[eapply ArithmeticSourceApplicationSelection.input;eapply ArithmeticSourceApplicationSelection.funded;eapply ArithmeticSourceApplicationObservations.source;exact O|eapply ArithmeticSourceBinderOffsets.application_input;exact O|exact E|exact go]. Qed.
End ArithmeticSourceLambdaGrades.
Print Assumptions ArithmeticSourceLambdaGrades.beta.
Print Assumptions ArithmeticSourceLambdaGrades.application.
