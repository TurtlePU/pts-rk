(** Retain the actual hidden product and both raw substituted children of an application generated inside a captured lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticNormalizedFacts ArithmeticCapturedSelectedHead ArithmeticCapturedApplicationSubstitution ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticSelectedVariableClassifier ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs.
Module ArithmeticCapturedInnerApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation limits:=ArithmeticCapturedGeneratedHeads.resources.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation read:=ArithmeticCapturedBinderRows.row.
Local Abbreviation app:=(binary TApp).
Local Abbreviation sub Q a t x:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [Zero;a;t;x]).
Local Abbreviation nw Q op xs:=(ArithmeticNormalizedFacts.fact (normal_table Q)(Succ(normal_bound Q)) op xs).
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation orig:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation nl:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation wrap:=ArithmeticCapturedApplicationRead.wrap.
Local Abbreviation origin Q s F a p:=(orig Q (Succ(s 0))(xt(s 1)(s 3)) F a (s 4)(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)(p 7)(p 8)).
Definition frame Q s F a x fr ar p:=And (origin Q s F a p)
 (And (Not (nl F))(And (Eq x(app fr ar))(And (sub Q (s 2) F fr)(sub Q (s 2) a ar)))).
Lemma frame_ren Q s F a x fr ar p f:rename_formula f (frame Q s F a x fr ar p)=
 frame (rename_parameters f Q)(act f s)(rn f F)(rn f a)(rn f x)(rn f fr)(rn f ar)(act f p).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename,!fact_rename.
 unfold Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Theorem original G Q s b x h y j F a X (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))(E:derives G (Eq b(app F a)))
 (use:forall J f p fr ar,move G J f->derives J (frame (rename_parameters f Q)(act f s)(rn f F)(rn f a)(rn f x) fr ar p)->derives J (rename_formula f X)):derives G X.
Proof.
 assert (tb:derives G (ty Q (Succ(s 0))(xt(s 1)(s 3)) b (s 4))) by near R.
 assert (tn:derives G (ty Q (Succ(s 0))(xt(s 1)(s 3))(app F a)(s 4))).
 { eapply ArithmeticFactTransport.transport;[|exact tb];eqs. }
 assert (nf0:derives G (nf Q (Succ(s 0)) b)) by near R.
 assert (na:derives G (nf Q (Succ(s 0))(app F a))) by (eapply ArithmeticFactTransport.transport;[|exact nf0];eqs).
 pose proof (ArithmeticJointBetaInputs.source_not_lambda G Q (Succ(s 0)) F a M na) as non.
 pose proof (ArithmeticSourceBetaApplicationParts.children G Q (Succ(s 0)) b F a M nf0 E) as kids.
 eapply (ArithmeticNormalizedApplicationOrigin.observe G Q (Succ(s 0))(xt(s 1)(s 3)) F a (s 4) X M tn (and_right _ _ _ kids)).
 intros J f U B ca av cb bv t dc dt m so;pose proof (m _ R) as r;rewrite ArithmeticCapturedLowerEntry.row_ren in r.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 eapply (ArithmeticCapturedApplicationSubstitution.project J (rename_parameters f Q) Zero (rn f(s 2))(rn f b)(rn f F)(rn f a)(rn f x) _ mq e);[near r|].
 intros K g fr ar mg ex rf ra;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (p:=fun i=>nth i [rn g U;rn g B;rn g ca;rn g av;rn g cb;rn g bv;rn g t;rn g dc;rn g dt] Zero).
 pose (fg:=fun i=>g(f i));pose (mv:=join _ _ _ _ _ m mg).
 pose proof (mg _ so) as org;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren in org;cbn [rename_term] in org;
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in org.
 pose proof (mv _ non) as n0;change (derives K (Not (rename_formula fg(nl F)))) in n0;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in n0.
 rewrite ArithmeticEquality.rename_term_comp in ex.
 change (derives K (sub (rename_parameters g(rename_parameters f Q))(rn g(rn f(s 2)))(rn g(rn f F)) fr)) in rf.
 change (derives K (sub (rename_parameters g(rename_parameters f Q))(rn g(rn f(s 2)))(rn g(rn f a)) ar)) in ra.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rf,ra.
 eapply (use K fg p fr ar mv);unfold frame;repeat first [exact org|exact n0|exact ex|exact rf|exact ra|apply and_intro].
Qed.
End ArithmeticCapturedInnerApplication.
Print Assumptions ArithmeticCapturedInnerApplication.original.
