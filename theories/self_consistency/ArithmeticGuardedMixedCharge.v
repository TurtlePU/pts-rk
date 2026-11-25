(** Count a new functional head once. A returned lambda already present in
    the source keeps the counter and exposes its proper original body.
    Both choices preserve the same arithmetic count-plus-grade bound. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses
 ArithmeticTypedEnvironmentSyntax ArithmeticGuardedOperandCases ArithmeticCapturedLowerEntry ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup
 ArithmeticGuardedReturnPlateau ArithmeticGuardedReturnedGrade ArithmeticTypedProductGrades.
Module ArithmeticGuardedMixedCharge.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation nl:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition count mark k:=if mark:bool then Succ k else k.
Definition head (mark:bool) c A u:=if mark then Not(nl c) else And (Eq c(lam A u))(Le (Succ u) c).
Definition paid mark k a b:=Le (Add (count mark k) b)(Add k a).
Lemma step G (mark:bool) k a b (D:derives G (if mark then Le(Succ b) a else Le b a)):derives G (paid mark k a b).
Proof. destruct mark;unfold paid,count.
 - eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone;exact D].
 - apply ArithmeticAdditionOrder.right_monotone;exact D.
Qed.
Theorem advance G P Q S s t b x h y j c X H Y K A u k Z (MQ:derives G (conditions Q))(MS:derives G (conditions S))
 (I:derives G (inc P S))(J:derives G (inc Q S))(R:derives G (row P s b x h y j))(R1:derives G (row Q t c X H Y K))
 (depth:derives G (Eq(s 0)(t 0)))(ctx:derives G (Eq(s 1)(t 1)))(cls:derives G (Eq(s 6)(pi(t 3)(t 4))))(ret:derives G (Eq(t 5)(lam A u)))
 (use:forall L f mark ann body,mv G L f->derives L (head mark (rn f c) ann body)->
 derives L (paid mark (rn f k)(rn f(s 10))(rn f(t 10)))->derives L (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticGuardedReturnPlateau.next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MS I J R R1 depth ctx cls) as bounds.
 eapply ArithmeticGuardedOperandCases.choose;[exact MQ|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R1))))| |].
 - intros L f m no;apply (use L f true Zero Zero m no),step.
   pose proof (m _ MQ) as mm;rewrite conditions_rename in mm;pose proof (m _ R1) as r1;rewrite ArithmeticCapturedLowerEntry.row_ren in r1.
   pose proof (m _ ret) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticGuardedReturnedGrade.limits _ _ _ _ _ _ _ _ _ _ mm r1 no e)|exact (m _ (and_left _ _ _ bounds))].
 - intros L f B body m e;apply (use L f false B body m).
   + apply and_intro;[exact e|eapply right_equality;[apply symmetry;exact e|apply ArithmeticBinaryConstructors.second_bound]].
   + apply step;exact (m _ (and_right _ _ _ bounds)).
Qed.
End ArithmeticGuardedMixedCharge.
Print Assumptions ArithmeticGuardedMixedCharge.advance.
