(** The physical pair is ranked by the sum of its two proof codes. A
    separate comparison block starts at e 4, after the source equations.
    The six fixed site parameters begin at e 8. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require StagePacket Occurrence.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticTypedVariable
 ArithmeticCallSyntax ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticClauseFormula.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation st:=subst_term.
Local Abbreviation mapped:=RoundLogic.mapped.
Definition sites (e:nat->term)i:=e(8+i).
Definition pos b r:=Add b(Mul(Exp(numeral 14))(Succ r)).
Definition limit (e:nat->term):=Add(e 7)(Add(e 0)(Storage.ceiling(e 0))).
Definition inputs (e a:nat->term) r:=
 And(Eq(Add(a 0)(a 1))r)(And(Le(a 0)(e 3))(And(Le(a 1)(e 3))
 (And(fact(e 1)(Succ(e 0))Tree[a 0;tj(a 2)(a 3)(a 4)(a 5)])
 (And(fact(e 1)(Succ(e 0))Tree[a 1;tj(a 2)(a 3)(a 4)(a 6)])
 (And(fact(e 1)(Succ(e 0))Natural[a 2;a 7])
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 0)(a 8)(a 9))
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 1)(a 10)(a 11))
 (ArithmeticBoundedDigits.digitF(e 5)(e 6)(pos(e 4)r)(a 12))))))))).
Definition output e z n T U x y:=And(Eq x y)(StagePacket.packet e z n T U).
Definition branch e a r:=Imp(inputs e a r)(output (sites e)(a 12)(a 7)(a 5)(a 6)(a 8)(a 10)).
Definition level e r:=alls 13(limit e)(branch(mapped(up 13)e)Var(up 13 r)).
Lemma bounded_level e r:bounded(level e r).
Proof. apply alls_bounded,bounded_imp;[unfold inputs|unfold output];
 repeat first[apply bounded_and|apply fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply StagePacket.small|constructor].
Qed.
Lemma branch_sub e a r f:subst_formula f(branch e a r)=branch(mapped(st f)e)(mapped(st f)a)(st f r).
Proof. unfold branch,inputs,output,SubjectTags.row;cbn[subst_formula];rewrite !fact_subst,StagePacket.packet_sub,
 ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
 unfold pos,tj;cbn[map st];rewrite !TagPackets.ceiling_sub, !ArithmeticCallSyntax.numeral_subst,!ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity.
Qed.
Theorem read G e r a (P:derives G(level e r))(bounds:forall j,j<13->derives G(Le(a j)(limit e)))
 (rows:derives G(inputs e a r)):derives G(output (sites e)(a 12)(a 7)(a 5)(a 6)(a 8)(a 10)).
Proof.
 pose proof(ArithmeticUniversalBlocks.assigned 13 G(limit e)_ a bounds P)as all.
 rewrite branch_sub,ArithmeticLocalAssignments.assign_up in all.
 unfold branch,inputs,output,sites,mapped in all;cbn beta in all;rewrite !ArithmeticLocalAssignments.assign_up in all.
 erewrite (Occurrence.packet_ext _ (sites e)) in all by (intro i;apply ArithmeticLocalAssignments.assign_up).
 change(derives G(Imp(inputs e a r)(output (sites e)(a 12)(a 7)(a 5)(a 6)(a 8)(a 10))))in all.
 exact(imp_elim _ _ _ all rows).
Qed.
Theorem peel_left G p child q (strict:derives G(Le(Succ child)p)):
 derives G(Le(Succ(Add child q))(Add p q)).
Proof. exact(left_equality _ _ _ _ (ArithmeticSuccessorDeductions.left_successor G child q)
 (ArithmeticAdditionOrder.left_monotone _ _ _ q strict)). Qed.
Theorem peel_right G p q child (strict:derives G(Le(Succ child)q)):
 derives G(Le(Succ(Add p child))(Add p q)).
Proof. exact(left_equality _ _ _ _ (arithmetic G _ (addition_successor p child))
 (ArithmeticAdditionOrder.right_monotone _ _ _ p strict)). Qed.
Theorem pair_bound G c p q (L:derives G(Le p c))(R:derives G(Le q c)):
 derives G(Le(Add p q)(Add c c)).
Proof. exact(ArithmeticAdditionOrder.monotone _ _ _ _ _ L R). Qed.
Print Assumptions bounded_level.
Print Assumptions read.
Print Assumptions peel_left.
Print Assumptions peel_right.
Print Assumptions pair_bound.
