(** Reassemble the same two recursively certified lexical rows. Each retained
    binder consumes the selected-grade row from its own output body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticFactTransport ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedSubstitutionNodeData ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalRows ArithmeticStampCopyChildWitnesses ArithmeticStampCopyLexicalChildren.
Module ArithmeticStampCopyLexicalNodeRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren.ArithmeticStampCopyLexicalChildren.
Local Abbreviation fs:=(nat->term).
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rebuilt:=ArithmeticRankedSubstitutionNodeData.rebuilt.
Local Abbreviation nd b v:=(node(shape b v)).
Local Abbreviation sr b v:=(if b then ArithmeticSelectedStampProgram.Binder v else ArithmeticSelectedStampProgram.AppNode).
Local Abbreviation gr b v:=(if b then ArithmeticGuardedStampProgram.Binder v else ArithmeticGuardedStampProgram.ApplyNode).
Definition slots (p s:fs) b v j i g x1 x2 l r z:=match z with 0=>Add (p 19) j|1=>i|2=>g|3=>x1|4=>x2|5=>l|6=>r|7=>grade (shape b v) s|8=>s 10|_=>Zero end.
Record bounds G p b v s j x1 x2 l r:=Bounds {
 depth:derives G (Le (Add (p 19) j) (scalar p));source:derives G (Le (binary (tag(nd b v)) x1 x2) (scalar p));stamp:derives G (Le (rebuilt b v s l r) (scalar p));
 first_code:derives G (Le x1 (scalar p));second_code:derives G (Le x2 (scalar p));first_stamp:derives G (Le l (scalar p));second_stamp:derives G (Le r (scalar p));
 grade0:derives G (Le (grade (shape b v) s) (scalar p));domain:derives G (Le (s 10) (scalar p))}.
Definition costs G A p b v s k j x u a x1 x2 y l r (F:frame G A p (shape b v) s) (ctr:derives G (core p (s 1) (ArithmeticRankedRedexCases.source (shape b v) s) (ArithmeticRankedRedexCases.stamp (shape b v) s) k j x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (C:derives G (labels p b v s k a l r)):bounds G p b v s j x1 x2 l r.
Proof.
 pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as lop;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as rop;pose proof (and_left _ _ _ (and_right _ _ _ C)) as lcp;pose proof (and_right _ _ _ (and_right _ _ _ C)) as rcp.
 constructor;[exact (ArithmeticStampCopyLexicalRows.depth _ _ _ _ off)|eapply left_equality;[exact (and_left _ _ _ O)|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ op 3)]|eapply left_equality;[exact (and_left _ _ _ C)|exact (ArithmeticStampCopyLexicalRows.copy_field _ _ _ _ _ _ cp 4)]|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ lop 3)|exact (ArithmeticStampCopyLexicalRows.raw_field _ _ _ _ _ _ rop 3)|exact (ArithmeticStampCopyLexicalRows.copy_field _ _ _ _ _ _ lcp 4)|exact (ArithmeticStampCopyLexicalRows.copy_field _ _ _ _ _ _ rcp 4)| |].
 - eapply transitive;[exact (ArithmeticRankedCompactRows.field _ p _ _ _ _ _ _ 4 (parent F))|apply ArithmeticStampCopyLexicalRows.old].
 - eapply transitive;[apply (locals F 10);destruct b,v;cbn;lia|apply ArithmeticStampCopyLexicalRows.old].
Defined.
Definition prices G mode p b v s k j i x u a x1 x2 y l r (F:state G mode p (shape b v) s) (H:derives G (request mode p b v s k j i x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (C:derives G (labels p b v s k a l r)):bounds G p b v s j x1 x2 l r.
Proof. exact (costs G (motive mode) p b v s k j x u a x1 x2 y l r F (and_left _ _ _ H) O C). Defined.
Definition local G p b v s j i g x1 x2 l r (B:bounds G p b v s j x1 x2 l r) (I:derives G (Le i (scalar p))) (W:derives G (Le g (scalar p))) z:
 derives G (Le (slots p s b v j i g x1 x2 l r z) (scalar p)).
Proof. destruct B;destruct z as [|[|[|[|[|[|[|[|[|z]]]]]]]]];cbn [slots];first [assumption|apply zero]. Defined.
Definition select G p b v s j i x1 x2 l r (T:tables G p) (B:bounds G p b v s j x1 x2 l r) (I:derives G (Le i (scalar p))) (W:derives G (Le (p 8) (scalar p)))
 (L:derives G (targetS p j i x1 l (p 8))) (R:derives G (targetS p (next(nd b v) j) (next(nd b v) i) x2 r (p 8))):
 derives G (targetS p j i (binary (tag(nd b v)) x1 x2) (rebuilt b v s l r) (p 8)).
Proof.
 pose (w:=slots p s b v j i (p 8) x1 x2 l r);pose (add:=ArithmeticStampCopyLexicalRows.select G p (sr b v) w T (fun z _=>local _ _ _ _ _ _ _ _ _ _ _ _ B I W z)).
 destruct B;destruct b,v;apply add;try assumption;try apply eq_reflexivity;split;[exact L| |exact L| |exact L| |exact L|];first [exact R|eapply ArithmeticFactTransport.transport;[|exact R];repeat split;first [apply arithmetic,addition_successor|apply eq_reflexivity|exact tt]].
Defined.
Definition guard G p b v s j x1 x2 l r (T:tables G p) (B:bounds G p b v s j x1 x2 l r) (L:derives G (targetG p j x1 l)) (R:derives G (targetG p (next(nd b v) j) x2 r))
 (S:derives G (if b then targetS p (Succ j) Zero x2 r (s 10) else Eq Zero Zero)):derives G (targetG p j (binary (tag(nd b v)) x1 x2) (rebuilt b v s l r)).
Proof.
 pose (w:=slots p s b v j Zero Zero x1 x2 l r);pose (add:=ArithmeticStampCopyLexicalRows.guard G p (gr b v) w T (fun z _=>local _ _ _ _ _ _ _ _ _ _ _ _ B (zero G _) (zero G _) z)).
 destruct B;destruct b,v;apply add;first [assumption|exact tt|split;[exact L|first [exact R|eapply ArithmeticFactTransport.transport;[|exact R];repeat split;first [apply arithmetic,addition_successor|apply eq_reflexivity|exact tt]]]|eapply ArithmeticFactTransport.transport;[|exact S];repeat split;first [apply arithmetic,addition_successor|apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticStampCopyLexicalNodeRows.
Print Assumptions ArithmeticStampCopyLexicalNodeRows.guard.
