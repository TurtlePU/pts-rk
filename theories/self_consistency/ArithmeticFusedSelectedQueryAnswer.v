(** Resolve a selected classifier's immediate lambda query against the
    original domain of its physical replacement. Both requested scores
    appear in that domain's actual product formation, before any shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceProductTyping ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticLambdaCallOrigin ArithmeticFusedSelectedCall ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests
 ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedQueryLambda ArithmeticFusedSelectedQueryFormation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticCapturedBetaEndpoint ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryAnswer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation env:=(binary GExtend).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation book:=ArithmeticFusedSelectedQueryTable.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation Q:=ArithmeticFusedSelectedQuery.motive.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition domain P n D A c cv:=And(norm P n A)(sorted P n D A c cv).
Definition original G X n (a:fs) body (I:derives G(ArithmeticLambdaCallOrigin.input X (ArithmeticFusedSelectedCall.root n a)body)):
 derives G(domain(obs X)n(a 1)(a 2)(a 6)(a 7)).
Proof. pose (parts:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ I)))).
 apply and_intro;[field parts|apply and_intro;field parts]. Defined.
Lemma domain_ren P n D A c cv f:rename_formula f(domain P n D A c cv)=domain(rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f c)(rn f cv).
Proof. unfold domain;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticWorkerBodyLabelledLambda.sorted_rename;reflexivity. Qed.
Theorem at_query G X w p n D A c cv queried t l i j result
 (M:derives G(ready X))(C:derives G(cm(box w)))(B:derives G(book X w(p 29)))(limit:p 30=cap X w)
 (sz:w 0=Succ n)(ctx:w 1=env D A)(cut:w 4=Zero)(N:derives G(domain(obs X)n D A c cv))
 (K:derives G(key Q true p queried t l i j))(H:derives G(shape true t))
 (go:forall J f u v sa sb,mv G J f->derives J(Eq(rn f queried)(rn f(w 3)))->
  derives J(And(Eq(rn f t)(rn f(w 5)))(Eq(rn f l)(rn f(w 6))))->derives J(Eq(rn f A)(pi u v))->
  derives J(comp (rename_parameters f (obs X))(rn f n)(rn f D)u v(rn f cv)sa(rn f i)sb(rn f j))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply (ArithmeticFusedSelectedQueryLambda.at_lambda G X w p queried t l i j result M C B limit K H).
 intros J f s m W P o source agreement physical declared formed.
 unfold W,act in declared,formed;rewrite sz,ctx,cut,ArithmeticBinaryConstructors.binary_rename in declared;
 rewrite sz,ctx,ArithmeticBinaryConstructors.binary_rename in formed.
 pose proof (m _ N) as dom;rewrite domain_ren in dom.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 eapply (ArithmeticFusedSelectedQueryFormation.at_declaration J P (rn f n)(rn f D)(rn f A)(rn f c)(rn f cv)
  (o 0)(o 1)(o 2)(o 3)(o 4)(o 5) _ (and_left _ _ _ mm)(and_left _ _ _ dom)(and_right _ _ _ dom)declared formed).
 intros L z u v sa sb mz same product0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (g:=fun k=>z(f k));pose (both:=ArithmeticSourceStageSelection.compose G J L f z m mz).
 pose proof (mz _ (and_left _ _ _ agreement)) as dim;cbn [rename_formula] in dim.
 pose proof (mz _ physical) as exact_input;cbn [rename_formula] in exact_input.
 pose proof (mz _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ agreement)))) as nums;cbn [rename_formula] in nums.
 unfold W,act in dim,exact_input;repeat rewrite rename_term_comp in dim;repeat rewrite rename_term_comp in exact_input;repeat rewrite rename_term_comp in same;repeat rewrite rename_term_comp in product0;repeat rewrite rename_term_comp in nums.
 eapply (go L g u v sa sb both dim exact_input same).
 change (derives L(comp (rename_parameters z(rename_parameters f (obs X)))(rn g n)(rn g D)u v(rn g cv)sa(rn z(o 3))sb(rn z(o 5)))) in product0.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in product0.
 eapply ArithmeticFusedSelectedQueryFormation.prices;[exact product0|exact nums].
Qed.
End ArithmeticFusedSelectedQueryAnswer.
Print Assumptions ArithmeticFusedSelectedQueryAnswer.at_query.
