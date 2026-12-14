(** The literal original application reduces to its genuine proper binder children and three inner application cases. Every contracting inner case carries its proved source-rank descent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticCapturedVariableTyping ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticDomainSyntax ArithmeticSourceTreeInduction ArithmeticVariableIndexObservation ArithmeticSelectedVariableClassifier
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaSelection ArithmeticSourceBinderPass ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceVariableRank ArithmeticTypedSourceImageContext ArithmeticFundedDeclarationLookup
 ArithmeticSourceApplicationDeclarationOrigin ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedDependentApplication ArithmeticCapturedSourceApplication ArithmeticCapturedSourceVariables ArithmeticCapturedSortTyping ArithmeticCapturedApplicationOrigin ArithmeticTypedHeadCases ArithmeticBinaryConstructors ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticSelectedSourceHistories.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderCases ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedRecursiveCases ArithmeticCapturedSpineGrades ArithmeticCapturedInnerReadCases ArithmeticCapturedInnerApplication.
Module ArithmeticCapturedRankedCases.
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

Local Abbreviation head:=ArithmeticBinaryConstructors.tag.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation prep:=ArithmeticCapturedSourceApplication.child_cases.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation cap:=ArithmeticCapturedApplicationOrigin.history.

Local Abbreviation prod_kids:=ArithmeticCapturedBinderCases.product_children.
Local Abbreviation lam_kid:=ArithmeticCapturedBinderCases.lambda_child.
Local Abbreviation app:=(ArithmeticCheckerProgram.binary TApp).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation resources:=ArithmeticCapturedGeneratedHeads.resources.
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Abbreviation frame:=ArithmeticCapturedInnerApplication.frame.
Local Abbreviation result:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation rank:=ArithmeticCapturedSpineGrades.rank.
Definition branch G P Z s b x h y j F a:=forall J f kind p q fr ar,move G J f->
 derives J (row (rename_parameters f P)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j))->
 derives J (frame (rename_parameters f P)(act f s)(rn f F)(rn f a)(rn f x) fr ar p)->
 derives J (result kind (rename_parameters f P)(rn f(s 0)) fr ar (rn f h)(rn f(s 5)) q)->
 derives J (rank kind (rn f(s 8)) p)->derives J (rename_formula f (ty Z (s 0)(s 1)(s 5)(s 6))).
Definition children G Q Z s body x h y j:=forall L l shape A B,move G L l->
 derives L (Eq (rn l body)(ArithmeticCheckerProgram.binary (head shape) A B))->
 match shape with
 | ArithmeticBinaryConstructors.PiNode => prod_kids L (rename_parameters l Q)(rename_parameters l Z)(act l s) A B (rn l x)(rn l h)
 | ArithmeticBinaryConstructors.LamNode => lam_kid L (rename_parameters l Q)(rename_parameters l Z)(act l s) A B (rn l x)(rn l h)(rn l y)(rn l j)
 | ArithmeticBinaryConstructors.AppNode =>branch L (rename_parameters l Q)(rename_parameters l Z)(act l s)(rn l body)(rn l x)(rn l h)(rn l y)(rn l j) A B
 end.
Definition cut G Q Z s b x h y j (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))(work:children G Q Z s b x h y j):
 ArithmeticCapturedRecursiveCases.children G Q Z s b x h y j.
Proof.
 intros J f kind A B m shape;pose proof (work J f kind A B m shape) as use;destruct kind;[exact use|exact use|].
 intros _ _;pose proof (m _ M) as mq;rewrite conditions_rename in mq;pose proof (m _ R) as r;rewrite ArithmeticCapturedLowerEntry.row_ren in r.
 exact (ArithmeticCapturedSpineGrades.observe J (rename_parameters f Q)(act f s)(rn f b)(rn f x)(rn f h)(rn f y)(rn f j) A B _ mq r shape use).
Qed.
Definition obligations G P Z v n D F V u z grade:=forall J f Q A B ca av cb bv body,
 move G J f->store J (rename_parameters f P) Q (rename_parameters f Z)(rn f v)->
 derives J (Eq cb (rn f grade))->derives J (Eq (rn f F)(lam A body))->
 forall K g x h y j,move J K g->
 derives K (row (rename_parameters g Q)(act g(slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j)->
 children K (rename_parameters g Q)(rename_parameters g(rename_parameters f Z))(act g(slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j.
Theorem prepare G P Z v n D F V u z grade (work:obligations G P Z v n D F V u z grade):
 ArithmeticCapturedRecursiveCases.obligations G P Z v n D F V u z grade.
Proof.
 intros J f Q A B ca av cb bv body m place same shape K g x h y j mg row0.
 pose proof (mg _ (ArithmeticCapturedIntermediate.model _ _ _ _ _ place)) as mq;rewrite conditions_rename in mq.
 eapply cut;[exact mq|exact row0|exact (work J f Q A B ca av cb bv body m place same shape K g x h y j mg row0)].
Qed.
Theorem application (child:prep) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(ArithmeticCheckerProgram.binary TApp f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (Nu:derives G (nf (at_model b)(p 2) u))
 (node:forall J g k0 z0 f0 a0,move G J g->cap J (rn g v)(act g q)(act g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0->
 obligations J (at_model(moved g w))(at_model(moved g b))(rn g v)(rn g(p 2))(rn g(p 3))(rn g F)(rn g V)(rn g u)(rn g z)(rn g(p 13))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedRecursiveCases.application child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K O E P0 HF HA Nu).
 intros J g k0 z0 f0 a0 m hist.
 exact (prepare _ _ _ _ _ _ _ _ _ _ _ (node J g k0 z0 f0 a0 m hist)).
Qed.
End ArithmeticCapturedRankedCases.
Print Assumptions ArithmeticCapturedRankedCases.application.
