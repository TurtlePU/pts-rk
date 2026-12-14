(** The normalized dependent product at the actual classifier endpoint supplies
    both formations for the returned lambda. Only its body needs retyping. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticTypedSourcePackets ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderTyping ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroSelection ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticCallBounds ArithmeticSourceTypedEndpoint ArithmeticLambdaEndpointTyping ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping
 ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRead ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses.
Module ArithmeticCapturedLambdaTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation cost:=ArithmeticLambdaEndpointTyping.cost.
Local Abbreviation limits:=ArithmeticCapturedGeneratedHeads.resources.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation pair:=ArithmeticCapturedPairedBinders.pair.
Local Abbreviation scope:=ArithmeticPolynomialWorkerScope.capacity.
Local Abbreviation quote:=ArithmeticFusedDomainQuotation.capacity.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.
Definition term G Q L n D X t Y c a av b bv (M:derives G (conditions Q))(BS:derives G (Le (it 256 L)(syntax_bound Q)))(BN:derives G (Le (it 256 L)(normal_bound Q)))
 (N:derives G (Le n L))(D0:derives G (Le D L))(U:derives G (Le (lam X t) L))(Z:derives G (Le (pi X Y) L))
 (C:derives G (comp Q n D X Y c a av b bv))(T:derives G (ty Q (Succ n)(xt D X) t Y)):derives G (ty Q n D (lam X t)(pi X Y)).
Proof.
 pose proof (ArithmeticLambdaEndpointTyping.size _ _ _ _ _ _ N D0 U Z) as sz.
 assert (cs:derives G (Le (scope L)(syntax_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 83 ArithmeticPolynomialWorkerScope.capacity_subst ArithmeticSourceTypedEndpoint.scope_height),reflexive|eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 83 256);lia|exact BS]]).
 assert (cq:derives G (Le (quote L)(normal_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 107 ArithmeticSourceTypedEndpoint.quote_sub ArithmeticSourceTypedEndpoint.quote_height),reflexive|eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 107 256);lia|exact BN]]).
 eapply (ArithmeticFusedZeroBinderTyping.lambda G Q n D X Y t a av b bv L);first [exact M|exact cs|exact cq|exact N|get C|exact T|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact U]|eapply transitive;[|eapply transitive;[exact sz|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick].
Qed.
Theorem reenter G Q L n D u z X t Y c cv (M:derives G (conditions Q))(BS:derives G (Le (it 256 L)(syntax_bound Q)))(BN:derives G (Le (it 256 L)(normal_bound Q)))
 (N:derives G (Le n L))(D0:derives G (Le D L))(U:derives G (Le u L))(Z:derives G (Le z L))
 (E:derives G (Eq u(lam X t)))(K:derives G (Eq z(pi X Y)))(NZ:derives G (nf Q n z))(TZ:derives G (ty Q n D z (srt c)))(NC:derives G (raw Q Natural [c;cv]))
 (T:derives G (ty Q (Succ n)(xt D X) t Y)):derives G (ty Q n D u z).
Proof.
 assert (np:derives G (nf Q n (pi X Y))) by (eapply ArithmeticFactTransport.transport;[|exact NZ];eqs).
 assert (tp:derives G (ty Q n D (pi X Y)(srt c))) by (eapply ArithmeticFactTransport.transport;[|exact TZ];eqs).
 eapply (ArithmeticBetaProductTyping.at_sort G Q n D X Y (srt c) c cv);[exact M|exact np|exact tp|apply eq_reflexivity|exact NC|].
 intros J f a av b bv m comp0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;pose proof (m _ K) as k;cbn [rename_formula] in k;rewrite ArithmeticBinaryConstructors.binary_rename in k.
 pose proof (symmetry _ _ _ e) as ue;pose proof (symmetry _ _ _ k) as ze.
 assert (y:derives J (ty (rename_parameters f Q)(rn f n)(rn f D)(lam (rn f X)(rn f t))(pi (rn f X)(rn f Y)))).
 { eapply (term J (rename_parameters f Q)(rn f L) _ _ _ _ _ (rn f cv) a av b bv);[carry m M conditions_rename| | |exact (m _ N)|exact (m _ D0)|eapply left_equality;[exact e|exact (m _ U)]|eapply left_equality;[exact k|exact (m _ Z)]|exact comp0|].
   - pose proof (m _ BS) as sb;cbn [rename_formula] in sb;rewrite ArithmeticTermTowerBounds.iterate_rename in sb;exact sb.
   - pose proof (m _ BN) as nb;cbn [rename_formula] in nb;rewrite ArithmeticTermTowerBounds.iterate_rename in nb;exact nb.
   - pose proof (m _ T) as tg;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tg;exact tg. }
 eapply ArithmeticFactTransport.transport;[|exact y];eqs.
Qed.
Theorem on_pair G Q Z v s body x h y j A B C l q
 (M:derives G (conditions Z))(I:derives G (inc Q Z))(P:derives G (limits Q v s))(R:derives G (row Q s body x h y j))
 (H:derives G (pair Q (s 0) Zero (s 2) A B C x h (s 5) y j (s 6) l q))
 (T:derives G (ty Z (Succ(s 0))(xt(s 1)(l 5))(l 6)(q 6))):derives G (ty Z (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (and_left _ _ _ H) as lhs;pose proof (and_left _ _ _ (and_right _ _ _ H)) as rhs;pose proof (and_right _ _ _ (and_right _ _ _ H)) as agreed.
 assert (ez:derives G (Eq (s 6)(pi (l 5)(q 6)))) by (eapply transitivity;[exact (and_left _ _ _ (and_right _ _ _ rhs))|apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;get agreed|apply eq_reflexivity]]).
 eapply (reenter G Z (it 301 v)(s 0)(s 1)(s 5)(s 6)(l 5)(l 6)(q 6)(s 9)(s 10)).
 - exact M.
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 3413);lia|eapply transitive with (t:=syntax_bound Q);[get P|get I]].
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 3413);lia|eapply transitive with (t:=normal_bound Q);[get P|get I]].
 - eapply transitive;[get P|apply ArithmeticTermTowerBounds.increasing].
 - eapply transitive;[get P|apply ArithmeticTermTowerBounds.increasing].
 - get P.
 - get P.
 - get lhs.
 - exact ez.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ Q Z ArithmeticNormalizedProgram.Normal _ I);near R.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ Q Z ArithmeticNormalizedProgram.Typing _ I);near R.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ Q Z Natural _ I);near R.
 - exact T.
Qed.
End ArithmeticCapturedLambdaTyping.
Print Assumptions ArithmeticCapturedLambdaTyping.on_pair.
