(** A generated product uses the sorted types of its two proper children.
    The old product rule fixes their grades, and the actual classifier
    substitution and readback leave its sort unchanged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticTypedSourcePackets ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTypedSourceProductTyping ArithmeticBetaProductTyping ArithmeticProductEndpointTyping ArithmeticCapturedSortTyping ArithmeticCapturedGeneratedHeads
 ArithmeticCapturedLowerEntry ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRows ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticParallelPassBounds ArithmeticFusedCompactVariableOrigin.
Module ArithmeticCapturedProductTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation limits:=ArithmeticCapturedGeneratedHeads.resources.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation fr:=ArithmeticCapturedPairedBinders.fields.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.
Definition on_pair G Q Z v s body x h y j A B c cv a av b bv p
 (M:derives G (conditions Z))(I:derives G (inc Q Z))(P:derives G (limits Q v s))(R:derives G (row Q s body x h y j))
 (O:derives G (comp Q (Succ(s 0))(xt(s 1)(s 3)) A B cv a av b bv))(E:derives G (Eq (s 4)(srt c)))(NC:derives G (raw Q Natural [c;cv]))
 (H:derives G (fr Q false (s 0) Zero (s 2) A B x h (s 5) p))
 (T:derives G (ty Z (s 0)(s 1)(p 5)(srt a)))(U:derives G (ty Z (Succ(s 0))(xt(s 1)(p 5))(p 6)(srt b))):derives G (ty Z (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (ArithmeticCapturedSortTyping.fixed G Q (s 0)(s 2)(s 4)(s 6) y j c ltac:(get P) ltac:(near R) E) as ez.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as eu.
 assert (nu:derives G (nf Q (s 0)(pi(p 5)(p 6)))) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ R))))))];eqs).
 pose proof (ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ ltac:(get P) nu) as normal.
 pose (L:=it 301 v);assert (ss:derives G (Le c L)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact ez|get P]]).
 assert (value:derives G (ArithmeticFusedCompactVariableOrigin.typed Z (s 0)(s 1)(pi(p 5)(p 6))(srt c))).
 { eapply (ArithmeticProductEndpointTyping.product G Z L (s 0)(s 1)(p 5)(p 6) a av b bv c cv).
   - exact M.
   - unfold L;rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 3413);lia|eapply transitive with (t:=syntax_bound Q);[get P|get I]].
   - unfold L;rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 3413);lia|eapply transitive with (t:=normal_bound Q);[get P|get I]].
   - eapply transitive;[get P|apply ArithmeticTermTowerBounds.increasing].
   - eapply transitive;[get P|apply ArithmeticTermTowerBounds.increasing].
   - eapply left_equality;[exact eu|get P].
   - exact ss.
   - apply and_intro;[exact T|exact (ArithmeticTypedSourceTransfer.auxiliary _ Q Z ArithmeticNormalizedProgram.Normal _ I (and_left _ _ _ normal))].
   - apply and_intro;[exact U|exact (ArithmeticTypedSourceTransfer.auxiliary _ Q Z ArithmeticNormalizedProgram.Normal _ I (and_right _ _ _ normal))].
   - eapply (ArithmeticTypedSourceTransfer.numeric _ Q Z Natural _ I);get O.
   - eapply (ArithmeticTypedSourceTransfer.numeric _ Q Z Natural _ I);get O.
   - exact (ArithmeticTypedSourceTransfer.numeric _ Q Z Natural _ I NC).
   - eapply (ArithmeticTypedSourceTransfer.numeric _ Q Z Maximum _ I);get O. }
 pose proof (symmetry _ _ _ eu) as ue;eapply ArithmeticFactTransport.transport;[|eapply and_left;exact value];eqs.
Qed.
End ArithmeticCapturedProductTyping.
Print Assumptions ArithmeticCapturedProductTyping.on_pair.
