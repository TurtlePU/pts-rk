(** An operator in the original applicative tree is atomic normal. If its
    copied image already is a lambda, the selected variable supplied the
    physical replacement term and stamp. Its original lookup gives the exact
    product whose two grades are requested by the caller. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticNaturalFunctionality
 ArithmeticParallelHistorySortAgreement ArithmeticModelCarrier ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticNormalInversion ArithmeticFusedZeroHead
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedApplication
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedVariableClassifier ArithmeticVariableIndexObservation ArithmeticPrefixVariableSyntax ArithmeticRankedLookupInterfaces
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQueryRead ArithmeticFusedSelectedQuery
 ArithmeticFusedOccurrenceCopyRequests ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation src:=ArithmeticFusedSelectedQuerySource.source. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data.
Local Abbreviation lambda:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Definition neutral G X n D f x T o (M:derives G(ready X))(S:derives G(orig X n D f x T o)):
 derives G(Not(lambda true f)).
Proof.
 pose (P:=obs X);pose (model:=and_left _ _ _ M).
 pose (atomic:=and_left _ _ _ (ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.AppNode n f x model (and_left _ _ _ (and_left _ _ _ S)))).
 apply imp_intro;unfold lambda.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives ?K _=>
 pose (lift:=ArithmeticSourceModelWitnesses.under_block 2 (lambda true f::G) f
   (ArithmeticFusedOccurrenceCopyHead.point true (ArithmeticClauseFormula.up 2 f)(Var 1)(Var 0))) end.
 pose proof (lift _ (under _ _ _ model)) as cond;rewrite conditions_rename in cond.
 pose proof (lift _ (under _ _ _ atomic)) as atom;rewrite ArithmeticNormalizedFacts.fact_rename in atom.
 eapply ArithmeticNormalInversion.atomic_no_lambda;[exact (normal_model _ _ cond)|].
 eapply ArithmeticFactTransport.transport;[|exact atom];repeat first [split|exact tt|apply eq_reflexivity|apply here].
Defined.
Definition returned G X w s (M:derives G(ready X))(C:derives G(cm(box w)))(S:derives G(src X w s))(L:derives G(lambda true (s 17))):
 derives G(And(picked (box w)(w 4)(s 0))(And(Eq(s 17)(w 5))(Eq(s 19)(w 6)))).
Proof.
 pose (O:=and_left _ _ _ (and_right _ _ _ S));pose (action:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ S))).
 pose (branches:=ArithmeticOccurrenceCopyDescent.application G (box w)(w 4)(w 5)(w 6)(s 0)(s 1)(data s 10)(data s 12)(data s 5)
  (s 17)(s 18)(s 19)(s 20)(s 21)C action).
 pose (choices:=ArithmeticFusedOccurrenceCopyChoice.classify G (box w)(w 4)(w 5)(w 6)(s 0)(data s 10)(s 17)(s 19) C (and_left _ _ _ (and_right _ _ _ branches)) L).
 eapply or_elim;[exact choices|apply false_elim;eapply imp_elim;[apply under;exact (neutral G X (w 0)(w 1)(s 0)(s 1)(s 2)(data s) M O)|apply here]|].
 apply and_intro;[eapply and_left;apply here|do 2 eapply and_right;apply here].
Defined.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation Q:=ArithmeticFusedSelectedQuery.motive. Local Abbreviation agree:=ArithmeticFusedSelectedQueryRead.agrees.
Local Abbreviation book:=ArithmeticFusedSelectedQueryTable.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Definition declaration P n D k B:=And(Le(Succ k)n)(raw(syntax_table P)(Succ(syntax_bound P)) Lookup [D;k;B]).
Lemma declaration_ren P n D k B f:rename_formula f(declaration P n D k B)=declaration(rename_parameters f P)(rn f n)(rn f D)(rn f k)(rn f B).
Proof. unfold declaration;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition at_variable G P b n D k t T (M:derives G(conditions P))(C:derives G(cm b))(N:derives G(picked b k t))(T0:derives G(ty P n D t T)):
 derives G(declaration P n D k T).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true b k t Zero Zero Zero _ N).
 intros J f c m _ name;rewrite declaration_ren;pose (R:=rename_parameters f P).
 pose proof (m _ M) as M0;rewrite conditions_rename in M0.
 pose proof (m _ C) as C0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in C0.
 pose proof (m _ T0) as typ;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in typ.
 pose (nm:=and_right _ _ _ name).
 assert (typed:derives J(ty R (rn f n)(rn f D)(var(c 0))(rn f T))).
 { eapply ArithmeticFactTransport.transport;[|exact typ];repeat first [split|exact tt|apply eq_reflexivity|eapply and_left;exact name]. }
 eapply (ArithmeticVariableIndexObservation.observe J R _ _ _ _ _ M0 typed).
 intros K z i mz original;rewrite declaration_ren.
 pose proof (mz _ typed) as tyz;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tyz.
 pose proof (mz _ M0) as mk;rewrite conditions_rename in mk;pose (Pz:=rename_parameters z R).
 pose proof (mz _ (and_left _ _ _ C0)) as raw0;rewrite ArithmeticCheckerFacts.model_rename in raw0.
 assert (saved:derives J(raw (rn f(b 1))(Succ(rn f(b 0))) Natural[c 0;rn f k])) by exact nm.
 pose proof (mz _ saved) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 pose (eq:=ArithmeticParallelHistorySortAgreement.number K (syntax_bound Pz)(syntax_table Pz)(rn z(rn f(b 0)))(rn z(rn f(b 1)))
  (rn z(c 0))(rn z(c 0))i(rn z(rn f k))(original_model _ _ mk)raw0(eq_reflexivity _ _)original nn).
 assert (native:derives K(raw (syntax_table Pz)(Succ(syntax_bound Pz)) Natural[rn z(c 0);rn z(rn f k)])).
 { eapply ArithmeticFactTransport.transport;[|exact original];repeat first [split|exact tt|apply eq_reflexivity|exact eq]. }
 exact (ArithmeticSelectedVariableClassifier.at_index _ Pz _ _ _ _ _ mk native tyz).
Defined.
Theorem at_lambda G X w p n t l i j result (M:derives G(ready X))(C:derives G(cm(box w)))(B:derives G(book X w(p 29)))(limit:p 30=cap X w)
 (K:derives G(key Q true p n t l i j))(H:derives G(lambda true t))
 (go:forall J f s,mv G J f->let W:=act f w in let P:=obs(ren f X) in let o:=data s in
  derives J(src (ren f X)W s)->derives J(agree true W(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)s)->
  derives J(And(Eq(rn f t)(W 5))(Eq(rn f l)(W 6)))->
  derives J(declaration P (W 0)(W 1)(W 4)(pi(o 0)(o 1)))->
  derives J(grades P (W 0)(W 1)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply (ArithmeticFusedSelectedQueryRead.read G X w p true n t l i j result B limit K).
 intros J f s m S V;pose (W:=act f w);pose (Y:=ren f X);pose (P:=obs Y);pose (o:=data s).
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ C) as cc;rewrite ArithmeticOccurrenceCopyDescent.models_ren in cc.
 pose proof (m _ H) as lh;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in lh.
 pose (et:=and_left _ _ _ (and_right _ _ _ V));pose (el:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V))).
 assert (has:derives J(lambda true (s 17))).
 { pose proof (eq_subst J (rn f t)(s 17)(lambda true (Var 0))et) as cast.
   unfold inst in cast;rewrite !ArithmeticFusedOccurrenceCopyHead.shape_sub in cast;exact (cast lh). }
 pose (hit:=returned J Y W s mm cc S has).
 pose (typed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ S))).
 eapply (go J f s m S V);[apply and_intro;eapply transitivity;[exact et|eapply and_left;eapply and_right;exact hit|exact el|do 2 eapply and_right;exact hit]| |].
 - eapply (at_variable J P (box W)(W 0)(W 1)(W 4)(s 0)(pi(o 0)(o 1)));[eapply and_left;exact mm|exact cc|eapply and_left;exact hit|eapply and_left;do 2 eapply and_right;exact typed].
 - do 4 eapply and_right;exact typed.
Qed.
End ArithmeticFusedSelectedQueryLambda.
Print Assumptions ArithmeticFusedSelectedQueryLambda.returned.
Print Assumptions ArithmeticFusedSelectedQueryLambda.at_lambda.
