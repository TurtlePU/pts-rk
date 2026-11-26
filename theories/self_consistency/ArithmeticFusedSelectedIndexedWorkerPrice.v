(** A price rule at the original application's typed position licenses a
    complete physical worker. Only the source depth, context, selected
    index, and preceding operand are passed back to that rule. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFusedOccurrenceCopyHead ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedAccepted ArithmeticFusedSelectedIndexedBooked
 ArithmeticDevelopedIndexedResources ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedWorkerPrice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation actual:=ArithmeticFusedSelectedIndexedWorker.actual. Local Abbreviation slots:=ArithmeticFusedSelectedIndexedWorker.slots. Local Abbreviation license:=ArithmeticFusedSelectedIndexedAccepted.license.
Local Abbreviation setup:=ArithmeticDevelopedIndexedResources.fields. Local Abbreviation certified:=ArithmeticFusedSelectedIndexedBooked.certified.
Definition rate G X Z(r:fs):=forall K f P (w:fs) y mark d oh th g h,mv G K f->w 0=Succ(rn f(r 0))->w 1=rn f(r 2)->w 3=rn f(r 0)->
 w 4=rn f(r 1)->w 5=rn f(r 6)->license K(ren f X)(rn f Z)P w(rn f(r 3))(rn f(r 7))(rn f(r 5))y mark d oh th g h.
Theorem at_worker G X Z r d y W R (inputs:derives G(actual X Z r))(rigid:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 6))))(price:rate G X Z r):certified G X Z r d y W R.
Proof.
 intros I M J f s o p B mark out extra a result later E packet use.
 eapply(ArithmeticFusedSelectedIndexedWorker.at_worker G X Z r d y W R I M J f s o p B mark out extra a result inputs later E packet).
 intros K k P more;eapply ArithmeticFusedSelectedIndexedAccepted.pay;[| |exact(use K k P more)].
 {apply ArithmeticFusedPathDeclarationVariableLaw.neutral;change(derives K(Not(ArithmeticFusedOccurrenceCopyHead.shape true(rn k(s 17)))));rewrite(E 17).
  pose proof(more _ (later _ rigid))as no0;unfold Not in no0;cbn[rename_formula]in no0;rewrite !ArithmeticFusedOccurrenceCopyHead.shape_ren in no0;exact no0. }
 pose(fk:=fun j=>k(f j));pose(v:=rr k(setup s(rn f(r 2))(rn f Z)B Zero));pose(merged:=ArithmeticSourceStageSelection.compose _ _ _ _ _ later more).
 rewrite ren_comp;repeat rewrite rename_term_comp.
 eapply(price K fk P v _ _ _ _ _ _ _ merged).
 - change(rn k(s 29)=Succ(rn fk(r 0)));rewrite(E 29);exact(rename_term_comp(Succ(r 0))k f).
 - exact(rename_term_comp(r 2)k f).
 - change(rn k(s 26)=rn fk(r 0));rewrite(E 26);exact(rename_term_comp(r 0)k f).
 - change(rn k(s 34)=rn fk(r 1));rewrite(E 34);exact(rename_term_comp(r 1)k f).
 - change(rn k(s 17)=rn fk(r 6));rewrite(E 17);exact(rename_term_comp(r 6)k f).
Qed.
End ArithmeticFusedSelectedIndexedWorkerPrice.
Print Assumptions ArithmeticFusedSelectedIndexedWorkerPrice.at_worker.
