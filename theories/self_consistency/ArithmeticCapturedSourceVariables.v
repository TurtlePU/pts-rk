(** Any variable in the projected binder body closes the generated lower
    typing obligation. The original rule and its context image furnish an
    arbitrary older declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticCapturedVariableTyping ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticDomainSyntax ArithmeticSourceTreeInduction ArithmeticVariableIndexObservation ArithmeticSelectedVariableClassifier
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaSelection ArithmeticSourceBinderPass ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceVariableRank ArithmeticTypedSourceImageContext ArithmeticFundedDeclarationLookup
 ArithmeticSourceApplicationDeclarationOrigin ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations.
Module ArithmeticCapturedSourceVariables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation var:=(unary TVar).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation src:=ArithmeticSourceApplicationDeclarationOrigin.origin.
Local Abbreviation cert:=ArithmeticSourceTreeInduction.certificate.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation store:=ArithmeticCapturedIntermediate.room.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.
Definition origin G e a b c r d i k w p wa wc wt wx v q j h u z
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z):(cert G e*src G e w (p 2)(p 1)(p 3))%type.
Proof.
 destruct O as [[tr o bg rr da dc dt dx] guard last fr whole class].
 pose proof (ArithmeticTypedSourceVariableRank.coordinates G (e 0)(e 1) c ArithmeticTypedSourceContextOrigin.equal_case (p 0)(p 1) _ (p 2) ltac:(get bg) ltac:(get o) ltac:(get bg)) as bounds.
 split;[get bg|];eapply (ArithmeticSourceApplicationDeclarationOrigin.Origin _ _ _ _ _ _ c);[eapply and_right;exact guard|exact bounds|eapply and_left;exact guard|].
 eapply ArithmeticTypedSourceImageContext.prefix_up;[exact (ArithmeticSourceBinderPass.in_body tr)|apply (ArithmeticSourceBinderPass.domain_prefix tr);get bg].
Qed.
Definition facts Q v s b x h y j a:=And (conditions Q)(And (Le (it 3413 v)(syntax_bound Q))(And (Le (it 3413 v)(normal_bound Q))
 (And (Le (s 0) v)(And (Le (s 1) v)(And (Le (s 6)(it 301 v))(And (Eq b(var a))(row Q s b x h y j))))))).
Lemma facts_ren Q v s b x h y j a f:rename_formula f (facts Q v s b x h y j a)=facts (rename_parameters f Q)(rn f v)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j)(rn f a).
Proof. unfold facts;cbn [rename_formula];rewrite conditions_rename,!ArithmeticTermTowerBounds.iterate_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticCapturedLowerEntry.row_ren;reflexivity. Qed.
Definition older G e mid C Q v s b x h y j a i (T:cert G e)(O:src G e mid (s 0) C (s 1))(P:derives G (inc (at_model mid) Q))
 (F:derives G (facts Q v s b x h y j a))(N:derives G (raw Q Natural [a;Succ i])):derives G (ty Q (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (ArithmeticCapturedVariableTyping.variable _ Q s b x h y j a ltac:(get F) ltac:(get F)) as vt.
 pose proof (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ ltac:(get F) N vt) as vr.
 pose proof (ArithmeticSourceApplicationDeclarationOrigin.select _ _ _ _ _ _ i T O (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ vr))) as original.
 eapply ArithmeticFundedDeclarationLookup.observe;[exact original|];intros J g U grade val m lookup normal sorted;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (m _ F) as f0;rewrite facts_ren in f0;pose proof (m _ P) as p0;rewrite ArithmeticTypedSourceTransfer.includes_rename in p0.
 eapply (ArithmeticCapturedVariableTyping.older J (rename_parameters g Q)(rn g v)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a)(rn g i) U);
 first [get f0|carry m N fact_rename|exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ p0 lookup)|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ p0 normal)].
Qed.
Definition by_index G e mid C Q v s b x h y j a i (T:cert G e)(O:src G e mid (s 0) C (s 1))(P:derives G (inc (at_model mid) Q))
 (F:derives G (facts Q v s b x h y j a))(N:derives G (raw Q Natural [a;i])):derives G (ty Q (s 0)(s 1)(s 5)(s 6)).
Proof.
 eapply ArithmeticVariableIndexObservation.split;[exact N| |].
 - intros J g m zero;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;pose proof (m _ F) as f0;rewrite facts_ren in f0.
   eapply (ArithmeticCapturedVariableTyping.zero J (rename_parameters g Q)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a));[get f0|get f0|get f0|exact zero].
 - intros J g k m nonzero;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;pose proof (m _ F) as f0;rewrite facts_ren in f0.
   eapply (older J (act g e)(moved g mid)(rn g C)(rename_parameters g Q)(rn g v)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a) k).
   + carry m T model_rename.
   + exact (ArithmeticSourceApplicationDeclarationOrigin.lift _ _ _ _ _ _ _ _ m O).
   + pose proof (m _ P) as p0;rewrite ArithmeticTypedSourceTransfer.includes_rename,at_model_rename in p0;exact p0.
   + exact f0.
   + exact nonzero.
Qed.
Theorem variable G e mid C Q v s b x h y j a (T:cert G e)(O:src G e mid (s 0) C (s 1))(P:derives G (inc (at_model mid) Q))
 (F:derives G (facts Q v s b x h y j a)):derives G (ty Q (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (ArithmeticCapturedVariableTyping.variable _ Q s b x h y j a ltac:(get F) ltac:(get F)) as vt.
 eapply (ArithmeticVariableIndexObservation.observe G Q _ _ a _ _ ltac:(get F) vt);intros J g i m N;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (by_index J (act g e)(moved g mid)(rn g C)(rename_parameters g Q)(rn g v)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a) i).
 - carry m T model_rename.
 - exact (ArithmeticSourceApplicationDeclarationOrigin.lift _ _ _ _ _ _ _ _ m O).
 - pose proof (m _ P) as p0;rewrite ArithmeticTypedSourceTransfer.includes_rename,at_model_rename in p0;exact p0.
 - carry m F facts_ren.
 - exact N.
Qed.
Theorem literal G e a b c r d i k w p wa wc wt wx v q j h u z Q arg A B ca av cb bv body x h0 y j0 name
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(Place:store G (at_model w) Q (at_model b) v)
 (E:derives G (Eq body (var name)))(R:derives G (row Q (slots (p 2)(p 3) arg A B u z ca av cb bv) body x h0 y j0)):
 derives G (ty Q (p 2)(p 3) u z).
Proof.
 pose proof (origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [cert0 src0].
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as budget;destruct budget as [mp mz pi sw nw sr nr depth ctx].
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as sz.
 destruct Place as [mq p0 q0 sx nx bs bn bounds storage].
 eapply (variable G e w (p 1) Q v (slots (p 2)(p 3) arg A B u z ca av cb bv) body x h0 y j0 name);[exact cert0|exact src0|exact p0|].
 unfold facts,slots;cbn [nth];repeat first [exact mq|exact sx|exact nx|exact depth|exact ctx|get sz|exact E|exact R|apply and_intro].
Qed.
End ArithmeticCapturedSourceVariables.
Print Assumptions ArithmeticCapturedSourceVariables.literal.
