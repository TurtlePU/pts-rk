(** The result product of an application-headed operator carries exactly
    the two component grades requested by its enclosing original call. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallCongruence ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticTypedSourceProductTyping ArithmeticBetaProductTyping ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedApplication ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticApplicationGradeDecoration ArithmeticSourceModelWitnesses
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedSpineView ArithmeticFusedSelectedSpineStart
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort).
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model.
Local Abbreviation branch:=ArithmeticFusedSelectedSpineView.branch. Local Abbreviation frame:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition component_pair G X n D f x T o u v j (M:derives G (ready X))
 (outer:derives G(orig X n D f x T o))(inner:derives G(orig X n D u v (pi(o 0)(o 1))j)):
 derives G(comp (obs X)n D (o 0)(o 1)(j 5)(o 2)(o 3)(o 4)(o 5)).
Proof.
 pose (parent:=and_left _ _ _ outer);pose (child:=and_left _ _ _ (and_right _ _ _ inner)).
 assert (cost:derives G(grades (obs X)n D (o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by field parent.
 eapply (ArithmeticBetaProductTyping.at_sort G (obs X)n D (o 0)(o 1)(sort(j 4))(j 4)(j 5));
 [field M|field child|field child|apply eq_reflexivity|field child|].
 intros K g a i b k m fresh;rewrite ArithmeticTypedSourceProductTyping.components_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ cost) as cc;rewrite ArithmeticRankedLookupInterfaces.grades_ren in cc.
 pose (P:=obs(ren g X));pose (domain:=and_left _ _ _ cc);pose (codomain:=and_right _ _ _ cc).
 assert (ei:derives K(Eq i(rn g(o 3)))).
 { eapply (ArithmeticWorkerBodyLabelledLambda.sorted_unique K P (rn g n)(rn g D)(rn g(o 0))a i (rn g(o 2)));[field mm|apply and_intro;[eapply and_left;do 5 eapply and_right;exact fresh|eapply and_left;exact fresh]|exact domain]. }
 assert (ek:derives K(Eq k(rn g(o 5)))).
 { eapply (ArithmeticWorkerBodyLabelledLambda.sorted_unique K P (Succ(rn g n))(binary GExtend (rn g D)(rn g(o 0)))(rn g(o 1))b k (rn g(o 4)));
   [field mm|apply and_intro;[do 6 eapply and_right;exact fresh|eapply and_left;eapply and_right;exact fresh]|exact codomain]. }
 apply and_intro;[field domain|apply and_intro;[field codomain|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fresh)))];
   split;[apply ArithmeticEquality.successor;exact ei|split;[exact ek|split;[apply eq_reflexivity|exact tt]]].
 - apply and_intro;[eapply and_left;do 3 eapply and_right;exact fresh|apply and_intro;[eapply and_left;do 4 eapply and_right;exact fresh|apply and_intro;[field domain|field codomain]]].
Defined.
Theorem at_operator G X n D Z u v x T o result (M:derives G (ready X))(S:derives G(model X n D Z))
 (source:derives G(orig X n D (app u v)x T o))(operator:derives G(branch X Z (app u v)(pi(o 0)(o 1))(o 10)))
 (go:forall K g j,mv G K g->derives K(orig (ren g X)(rn g n)(rn g D)(rn g u)(rn g v)(pi(rn g(o 0))(rn g(o 1)))j)->
  derives K(comp (obs(ren g X))(rn g n)(rn g D)(rn g(o 0))(rn g(o 1))(j 5)(rn g(o 2))(rn g(o 3))(rn g(o 4))(rn g(o 5)))->
  derives K(Eq (rn g(o 10))(ArithmeticFusedSelectedApplication.label j))->
  derives K(branch (ren g X)(rn g Z)(rn g u)(pi(j 0)(j 1))(j 10))->derives K(branch (ren g X)(rn g Z)(rn g v)(j 0)(j 12))->
  derives K(rename_formula g result)):derives G result.
Proof.
 assert (r:derives G(row X Z (app u v)(pi(o 0)(o 1))(o 10))).
 { eapply or_elim;[exact operator|apply false_elim;eapply imp_elim;[apply here|apply under,ArithmeticFusedSelectedSpineStart.present]|apply here]. }
 eapply ArithmeticFusedSelectedSpineView.view;[exact S|exact r|].
 intros K g j m inner label0 left right;rewrite ArithmeticBinaryConstructors.binary_rename in inner.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ source) as outer;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in outer.
 exact (go K g j m inner (component_pair K (ren g X)(rn g n)(rn g D)(app(rn g u)(rn g v))(rn g x)(rn g T)(frame g o)(rn g u)(rn g v)j mm outer inner) label0 left right).
Qed.
End ArithmeticFusedSelectedSpineProduct.
Print Assumptions ArithmeticFusedSelectedSpineProduct.at_operator.
