(** Read both formation indices with one projection supply allocated from
    the previous comparison digit. No selector model escapes the deduction. *)
From ManuscriptSourceStageTyping Require ScopedSorts.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptUntaggedEquality Require Sites StagePacket ProjectionModels.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=TypingProgram.sort.
Local Ltac move_sort lemma m h name:=
 pose proof(m _ h)as name;rewrite lemma in name;unfold U in name;rewrite !ArithmeticArgumentPruning.unary_rename in name.
Theorem both G e z n a b c d (tables:derives G(Sites.tables e))
 (rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))
 (domain:derives G(StagePacket.packet e z n(U a)(U b)))
 (family:derives G(StagePacket.packet e z(Succ n)(U c)(U d)))
 (L:derives G(ScopedSorts.choice e n(U a)))(R:derives G(ScopedSorts.choice e n(U b)))
 (F:derives G(ScopedSorts.choice e(Succ n)(U c)))(K:derives G(ScopedSorts.choice e(Succ n)(U d))):
 derives G(And(Eq a b)(Eq c d)).
Proof.
 eapply(ProjectionModels.allocate G z);intros J f X Y M P V m fund _ _.
 pose proof(m _ tables)as T;rewrite Sites.tables_ren in T.
 move_sort StagePacket.packet_ren m domain D. move_sort StagePacket.packet_ren m family C.
 move_sort ScopedSorts.moved m L A. move_sort ScopedSorts.moved m R B.
 move_sort ScopedSorts.moved m F leftFamily. move_sort ScopedSorts.moved m K K'.
 pose(room:=reflexive J(rn f z)). apply and_intro.
 - exact(ScopedSorts.from_choices _ _ _ _ _ _ _ T fund room room(m _ rw)(m _ sw)D A B).
 - exact(ScopedSorts.from_choices _ _ _ _ _ _ _ T fund room room(m _ rw)(m _ sw)C leftFamily K').
Qed.
Print Assumptions both.
