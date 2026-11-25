(** Restrict generated calls of a literal application to binary body shapes.
    The actual source context pays the complete sort and variable cases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticCapturedVariableTyping ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticDomainSyntax ArithmeticSourceTreeInduction ArithmeticVariableIndexObservation ArithmeticSelectedVariableClassifier
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaSelection ArithmeticSourceBinderPass ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceVariableRank ArithmeticTypedSourceImageContext ArithmeticFundedDeclarationLookup
 ArithmeticSourceApplicationDeclarationOrigin ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedDependentApplication ArithmeticCapturedSourceApplication ArithmeticCapturedSourceVariables ArithmeticCapturedSortTyping ArithmeticCapturedApplicationOrigin ArithmeticTypedHeadCases ArithmeticBinaryConstructors ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticSelectedSourceHistories.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderCases ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs ArithmeticFactTransport.
Module ArithmeticCapturedRecursiveCases.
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
Definition children G Q Z s body x h y j:=forall L l shape A B,move G L l->
 derives L (Eq (rn l body)(ArithmeticCheckerProgram.binary (head shape) A B))->
 match shape with
 | ArithmeticBinaryConstructors.PiNode => prod_kids L (rename_parameters l Q)(rename_parameters l Z)(act l s) A B (rn l x)(rn l h)
 | ArithmeticBinaryConstructors.LamNode => lam_kid L (rename_parameters l Q)(rename_parameters l Z)(act l s) A B (rn l x)(rn l h)(rn l y)(rn l j)
 | ArithmeticBinaryConstructors.AppNode =>
   derives L (Not (ArithmeticTypedEnvironmentSyntax.lambda A))->
   derives L (And (nf (rename_parameters l Q)(Succ(rn l(s 0))) A)(nf (rename_parameters l Q)(Succ(rn l(s 0))) B))->
   derives L (ty (rename_parameters l Z)(rn l(s 0))(rn l(s 1))(rn l(s 5))(rn l(s 6)))
 end.
Theorem dispatch G Q Z v s b x h y j (M:derives G (conditions Z))(I:derives G (inc Q Z))
 (P:derives G (resources Q v s))(R:derives G (row Q s b x h y j))(child:children G Q Z s b x h y j):
 ArithmeticCapturedGeneratedHeads.binary G Z s b.
Proof.
 intros L l head0 A B ml eq;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (child L l head0 A B ml eq) as smaller;destruct head0.
 - eapply (ArithmeticCapturedBinderCases.product L (rename_parameters l Q)(rename_parameters l Z)(rn l v)(act l s)(rn l b)(rn l x)(rn l h)(rn l y)(rn l j) A B);
   first [carry ml M conditions_rename|carry ml I ArithmeticTypedSourceTransfer.includes_rename|carry ml P ArithmeticCapturedGeneratedHeads.resources_ren|carry ml R ArithmeticCapturedLowerEntry.row_ren|exact eq|exact smaller].
 - eapply (ArithmeticCapturedBinderCases.lambda L (rename_parameters l Q)(rename_parameters l Z)(rn l v)(act l s)(rn l b)(rn l x)(rn l h)(rn l y)(rn l j) A B);
   first [carry ml M conditions_rename|carry ml I ArithmeticTypedSourceTransfer.includes_rename|carry ml P ArithmeticCapturedGeneratedHeads.resources_ren|carry ml R ArithmeticCapturedLowerEntry.row_ren|exact eq|exact smaller].
 - pose proof (ml _ R) as row0;rewrite ArithmeticCapturedLowerEntry.row_ren in row0.
   assert (mq:derives L (conditions (rename_parameters l Q))) by (pose proof (ml _ (and_left _ _ _ P)) as c;rewrite conditions_rename in c;exact c).
   assert (nb:derives L (nf (rename_parameters l Q)(Succ(rn l(s 0)))(rn l b))) by near row0.
   assert (nfapp:derives L (nf (rename_parameters l Q)(Succ(rn l(s 0)))(app A B))) by
    (eapply ArithmeticFactTransport.transport;[|exact nb];repeat first [split|exact tt|exact eq|apply eq_reflexivity]).
   exact (smaller (ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mq nfapp)
     (ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ mq nb eq)).
Qed.
Definition obligations G P Z v n D F V u z grade:=forall J f Q A B ca av cb bv body,
 move G J f->store J (rename_parameters f P) Q (rename_parameters f Z)(rn f v)->
 derives J (Eq cb (rn f grade))->derives J (Eq (rn f F)(lam A body))->
 forall K g x h y j,move J K g->
 derives K (row (rename_parameters g Q)(act g(slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j)->
 children K (rename_parameters g Q)(rename_parameters g(rename_parameters f Z))(act g(slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j.
Theorem prepare G e a b c r d i k w p wa wc wt wx v q j h u z F V (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (nodes:obligations G (at_model w)(at_model b) v (p 2)(p 3) F V u z (p 13)):
 ArithmeticCapturedGeneratedHeads.obligations G (at_model w)(at_model b) v (p 2)(p 3) F V u z (p 13).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as bound;destruct bound as [mp mz inc0 sw nw rs nr depth ctx].
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as size.
 intros J f Q A B ca av cb bv body m place grade shape K g x d0 y dc mg row0.
 pose (s0:=slots (rn f(p 2))(rn f(p 3))(rn f V) A B (rn f u)(rn f z) ca av cb bv).
 eapply (dispatch K (rename_parameters g Q)(rename_parameters g(rename_parameters f(at_model b)))(rn g(rn f v))(act g s0)(rn g body) x d0 y dc).
 - pose proof (m _ mz) as dest;rewrite conditions_rename in dest;carry mg dest conditions_rename.
 - carry mg (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place) ArithmeticTypedSourceTransfer.includes_rename.
 - assert (cost:derives J (resources Q (rn f v) s0)).
   { unfold resources,ArithmeticCapturedGeneratedHeads.resources,s0,slots;cbn [nth];pose proof (m _ size) as sz;cbn [rename_formula] in sz;rewrite ArithmeticTermTowerBounds.iterate_rename in sz.
     repeat first [exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ place)|exact (ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ place)|exact (ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ place)|exact (m _ depth)|exact (m _ ctx)|get sz|apply and_intro]. }
   carry mg cost ArithmeticCapturedGeneratedHeads.resources_ren.
 - exact row0.
 - exact (nodes J f Q A B ca av cb bv body m place grade shape K g x d0 y dc mg row0).
Qed.
Theorem application (child:prep) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(ArithmeticCheckerProgram.binary TApp f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (Nu:derives G (nf (at_model b)(p 2) u))
 (node:forall J g k0 z0 f0 a0,move G J g->cap J (rn g v)(act g q)(act g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0->
 obligations J (at_model(moved g w))(at_model(moved g b))(rn g v)(rn g(p 2))(rn g(p 3))(rn g F)(rn g V)(rn g u)(rn g z)(rn g(p 13))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedGeneratedHeads.application child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K O E P0 HF HA Nu).
 intros J g k0 z0 f0 a0 m hist.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 exact (prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g F)(rn g V) o1 (node J g k0 z0 f0 a0 m hist)).
Qed.
End ArithmeticCapturedRecursiveCases.
Print Assumptions ArithmeticCapturedRecursiveCases.application.
