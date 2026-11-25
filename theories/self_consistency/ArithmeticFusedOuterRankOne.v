(** A grade-at-most-one substitution of a normalized typed argument into a
    normalized subject and its classifier, using the original typing table. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticTypedSingleSetup
 ArithmeticFusedOuterApplication ArithmeticFusedOuterRootNames ArithmeticFusedOuterRootOutput
 ArithmeticFusedOuterRootIdentity ArithmeticFusedOuterRootSelect ArithmeticFusedIdentityLimit
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider.
Module ArithmeticFusedOuterRankOne.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation root:=ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation input:=ArithmeticFusedOuterRootOutput.input.
Local Abbreviation output:=ArithmeticFusedOuterRootOutput.output.
Local Abbreviation selected:=ArithmeticFusedOuterRootOutput.selected.
Local Abbreviation priced:=ArithmeticFusedOuterRootSelect.priced.
Definition run G H n D A u a av e t B c X (data:derives G (ArithmeticFusedOuterRootIdentity.data H n D A u a av t B c))
 (use:forall J f,mv G J f->forall I W maps tables R N q U Z,
 let E:=ext I (rn f u) in let s:=root (single f H) (rn f n) (rn f D) (rn f A) E (rn f e) W maps tables R N q U Z in
 derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (input (single f H) (rn f n) (rn f D) (rn f A) (rn f u) (rn f a) (rn f av) I (rn f t) (rn f B) (rn f c))->
 priced s->derives J (selected s)->derives J (output s (rn f n) (rn f D) E (rn f t) (rn f B) (rn f c))->derives J (rename_formula f X)):
 derives G X.
Proof.
 eapply ArithmeticFusedOuterRootIdentity.choose;[exact data|].
 intros J f move I small inp.
 eapply (ArithmeticFusedOuterRootSelect.run ArithmeticFusedOuterApplication.physical J (single f H)
 (rn f n) (rn f D) (rn f A) (rn f u) (rn f a) (rn f av) I (rn f e) (rn f t) (rn f B) (rn f c));[exact inp|].
 intros L g next W maps tables R N q U Z E s price paid outputs.
 pose proof (next _ small) as id;cbn [rename_formula] in id;rewrite ArithmeticFusedIdentityLimit.bound_rename,ArithmeticEquality.rename_term_comp in id.
 pose proof (next _ inp) as i0;rewrite ArithmeticFusedOuterRootOutput.input_ren,ArithmeticFusedOuterRootSelect.single_comp in i0.
 repeat rewrite ArithmeticEquality.rename_term_comp in i0.
 unfold s,E in price,paid,outputs;rewrite ArithmeticFusedOuterRootSelect.single_comp in price,paid,outputs.
 repeat rewrite ArithmeticEquality.rename_term_comp in price. repeat rewrite ArithmeticEquality.rename_term_comp in paid.
 repeat rewrite ArithmeticEquality.rename_term_comp in outputs.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use L (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move next) (rn g I) W maps tables R N q U Z);
 [exact id|exact i0|exact price|exact paid|exact outputs].
Defined.
End ArithmeticFusedOuterRankOne.
Print Assumptions ArithmeticFusedOuterRankOne.run.
