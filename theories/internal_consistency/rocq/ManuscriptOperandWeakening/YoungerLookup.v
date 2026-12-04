(** Extend both of the literal lookup tables at the newest declaration.
    The type uses the recorded shift of the old classifier. The grade is
    copied unchanged to the new numerical index. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCountedModelCarrier ArithmeticLookupConstructors ArithmeticCallSyntax
 ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptSignedShift Require RawBuild.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptOperandWeakening Require Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Lemma copy_six G a op xs(F:derives G(funded a))(row:derives G(fact(a 1)(Succ(a 0))op xs)):
 derives G(fact(a 11)(Succ(a 10))op xs).
Proof.
 pose(M:=base _ _ F);pose(le:=old_final _ _ M).
 apply(ArithmeticCountedModelCarrier.relative_fact _ TypingProgram.program (a 0)(a 3)(Succ(a 2))(a 1)(a 10)(a 9)(Succ(a 8))(a 11)op xs).
 - eapply transitive;[eapply RawBuild.original_reg;apply reflexive|].
   eapply transitive;[apply RawBuild.reg_room,M|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|apply six_room,M]].
 - apply ArithmeticSuccessorDeductions.successor_monotone,le.
 - exact(ArithmeticModelCarrier.original_included _ _ _ _ _ le(source_raw _ _ M)(target_raw _ _ M)).
 - exact(source_six _ _ M). - exact(target_six _ _ M). - exact row.
Qed.
Theorem grade G a E h i g(F:derives G(funded a))(small:Install.fit G(a 6)[E;h;i;g])(old:derives G(lookup(a 0)(a 1)E i g)):
 derives G(lookup(a 10)(a 11)(ext E h)(Succ i)g).
Proof. pose(M:=base _ _ F);apply(GradeSplice.install _ false (a 6)(a 10)(a 9)(Succ(a 8))(a 11) E h i g(target_six _ _ M)).
 - apply and_intro;[apply small;cbn[In];tauto|apply and_intro;[apply small;cbn[In];tauto|apply six_room,M]].
 - apply small;cbn[In];tauto. - apply small;cbn[In];tauto. - exact(copy_six _ _ _ _ F old).
Qed.
Theorem classifier G a D C i T T'(F:derives G(funded a))(room:derives G(Le(Workspace.price(a 6))(a 8)))
 (small:Install.fit G(a 6)[D;C;i;T'])(declaration:derives G(fact(a 9)(Succ(a 8))Code[C]))
 (old:derives G(fact(a 3)(Succ(a 2))Lookup[D;i;T]))(shift:derives G(graph(a 6)(a 7)Zero T T')):
 derives G(fact(a 9)(Succ(a 8))Lookup[ext D C;Succ i;T']).
Proof.
 pose(M:=base _ _ F);apply(ArithmeticLookupConstructors.successor G _ _ D C i T T'(target_raw _ _ M)declaration(old_end _ _ _ _ F old)(to_end _ _ _ _ F shift)).
 pose(t:=invoke Lookup[ext(Var 0)(Var 1);Succ(Var 2);Var 3]).
 pose proof(Workspace.pay G t _ _ ltac:(vm_compute;lia)(Install.at_field _ _ _ small))as paid.
 unfold t,ext in paid;rewrite ArithmeticCallSyntax.invoke_subst in paid;cbn[map]in paid;rewrite ArithmeticContextInsertionSyntax.binary_subst in paid.
 exact(transitive _ _ _ _ paid room).
Qed.
Print Assumptions grade.
Print Assumptions classifier.
