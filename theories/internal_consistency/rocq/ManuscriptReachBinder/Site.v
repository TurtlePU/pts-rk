(** Recover the retained declaration cut at bank four and the two unary
    Code rows at bank eight. The observed full shift is kept verbatim. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextSerialization ArithmeticScopeSerialization ArithmeticSubstitutionScope
 ArithmeticShiftModelRecovery ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticSubstitutionModelRecovery
 ArithmeticProjectedInputPrice ArithmeticProjectedRawInput ArithmeticDevelopedRawValueBound ArithmeticTermTowerBounds.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Import Invariant Services AbstractionView LambdaRule.
From ManuscriptDeletionWalk Require FamilyCut.
From ManuscriptReachBinder Require Inputs Annotation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition declaration G (p a w t:RoundLogic.env):=SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0).
Definition classified (p w:RoundLogic.env):=ArithmeticShiftOutputSyntax.certificate(p 10)(p 11)(w 1)Zero(w 7).
Definition changed(p w t:RoundLogic.env):=FamilyCut.has(p 14)(p 15)(w 1)(t 0).
Theorem derive G p a w t v (old:derives G(Inputs.old_six p))(packet:LambdaRule.packet G p a w)
 (F:Inputs.funding G p w v)(actual:derives G(shifts p a w t)):
 (declaration G p a w t*derives G(changed p w t)*derives G(classified p w))%type.
Proof.
 pose(I:=Inputs.build _ _ _ _ _ old packet F).
 destruct packet as [[[[env req]ranks]body]fits].
 pose(B:=raw_banks _ p env);pose(P:=model_at B 10 ltac:(cbn;tauto)).
 pose(T:=receiver _ p 0 _ eq_refl env).
 pose(rc:=model_at B 4 ltac:(cbn;tauto));pose(rs:=model_at B 6 ltac:(cbn;tauto));pose(rh:=model_at B 8 ltac:(cbn;tauto)).
 pose(si:=transitive _ _ _ _(bz _ _ B)(zw _ _ B)).
 pose(op4:=LookupBanks.copy _ _ B 2 4 ltac:(cbn;tauto)ltac:(cbn;tauto)(include_scope B)_ _(Inputs.replacement I)).
 pose(up46:=LookupBanks.copy _ _ B 4 6 ltac:(cbn;tauto)ltac:(cbn;tauto)(bv _ _ B)).
 pose(up:=LookupBanks.copy _ _ B 4 10 ltac:(cbn;tauto)ltac:(cbn;tauto)si).
 pose(sc:=Inputs.annotation I);pose(kn:=Inputs.cutoff I);pose(n:=Inputs.length I);pose(ann:=Inputs.annotation_size I).
 pose(op6:=up46 _ _ op4);pose(cut:=and_right _ _ _(and_right _ _ _ actual)).
 pose(allow:=it 32 v).
 pose(fee:=transitive _ _ _ _(ArithmeticProjectedInputPrice.raw_cost G allow allow(reflexive _ _))
  (transitive _ _ _ _(Inputs.nest G v 153 32 512 ltac:(lia))(Inputs.operations F))).
 pose(new:=ArithmeticSubstitutionModelRecovery.recover G(p 12)(p 13)(p 6)(p 7)allow(w 1)(w 2)(w 5)(a 5)(t 0)
  P rc fee kn(up _ _ sc)(up _ _ op4)cut(Inputs.below _ _ _ 32 n)(Inputs.below _ _ _ 32 ann)(Inputs.active F)).
 pose(post:=ArithmeticSubstitutionScope.scope_substitute G _ _ _ _ _ _ _ _ _ (scope_output B)rc rs kn sc op6 new).
 split;[split|].
 - constructor.
   + exact kn.
   + exact(Inputs.parent I).
   + exact(Inputs.replacement I).
   + exact(ArithmeticShiftModelRecovery.recover G _ _ _ _ _ _ _ _ _ _ rs rh P(shifting B)(zw _ _ B)(zero _ _)op6(and_left _ _ _ actual)).
   + exact sc.
   + exact new.
   + exact(ArithmeticContextSerialization.context_code _ _ _ _ _ _ _ rs rh(Inputs.serialization F)(Inputs.telescope I)).
   + exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ rs rh(Inputs.serialization F)post).
 - assert(arg:ArithmeticProjectedRawInput.scoped G(w 1)(w 5))by(exists(p 6),(p 7);split;[exact rc|exact op4]).
   assert(before:ArithmeticProjectedRawInput.scoped G(Succ(w 1))(a 5))by(exists(p 6),(p 7);split;[exact rc|exact sc]).
   pose(inc:=ArithmeticTermTowerBounds.increasing 2 G allow).
   pose(cost:=ArithmeticDevelopedRawValueBound.at_value G _ _ allow(w 1)(w 2)(w 5)(a 5)(t 0)rc new arg before kn
     (Inputs.below _ _ _ 34 n)(transitive _ _ _ _(Inputs.active F)inc)(Inputs.below _ _ _ 34 ann)).
   pose(rr:=transitive _ _ _ _(Inputs.nest G v 290 108 512 ltac:(lia))(transitive _ _ _ _(Inputs.operations F)si)).
   pose(vr:=transitive _ _ _ _ rr(transitive _ _ _ _(receiver _ p 7 _ eq_refl env)
    (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(p 22))(receiver _ p 4 _ eq_refl env)))).
   exact(Annotation.change G(p 12)(p 13)(p 14)(p 15)(w 1)(w 2)(w 5)(a 5)(t 0)(it 108 v) P T kn
    (Inputs.operand_code I)(Inputs.annotation_code I)cut rr vr(Inputs.below _ _ _ 108 n)cost).
 - exact(ArithmeticShiftTotality.shift_total _ _ _ _ _ _ _ _ rs rh(shifting B)(zero _ _)(Inputs.classifier I)).
Qed.
Print Assumptions derive.
