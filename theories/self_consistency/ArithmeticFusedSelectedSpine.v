(** The operator of the original classifier application may itself be
    an application. Replace its independently chosen decoration with the
    one obtained from its real application typing, then rebuild the parent
    without changing either product or its domain/codomain grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticRankStampRequest
 ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticOriginalApplicationBody ArithmeticNormalizedApplicationOrigin
 ArithmeticApplicationGradeDecoration ArithmeticFusedZeroHead ArithmeticFusedSelectedApplication ArithmeticRankedRedexProgram ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticFusedSelectedSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition insert (o:fs) l h j:=match j with 10=>l|11=>h|_=>o j end.
Definition replace_operator G X n D f x T o l h (M:derives G (ready X))
 (source:derives G (orig X n D f x T o))(typed:derives G (payload X n D f (o 9) l h)):
 derives G (orig X n D f x T (insert o l h)).
Proof.
 pose (data:=and_left _ _ _ source);pose (body:=and_right _ _ _ (and_right _ _ _ source)).
 apply and_intro;[exact data|apply and_intro;[eapply and_left;eapply and_right;exact source|]].
 eapply (ArithmeticApplicationGradeDecoration.label G X n D f x T (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 9) l h (o 12)(o 13));[exact M|exact data|field body|exact typed|field body].
Defined.

Theorem match_operator G X n D f x y T o j (M:derives G (ready X))
 (outer:derives G (orig X n D (app f x)y T o))(inner:derives G (orig X n D f x (pi(o 0)(o 1))j)):
 derives G (And (Eq (o 9)(j 5))(orig X n D (app f x)y T (insert o (label j)Zero))).
Proof.
 pose (Y:=obs X); pose (product:=pi(o 0)(o 1)).
 pose (outerT:=and_left _ _ _ outer);pose (innerP:=and_left _ _ _ (and_right _ _ _ inner)).
 pose (outerM:=and_right _ _ _ (and_right _ _ _ outer)).
 pose (innerM:=and_right _ _ _ (and_right _ _ _ inner)).
 assert (grades:derives G (ArithmeticRankedLookupInterfaces.grades Y n D (o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by field outerT.
 assert (match0:derives G (Eq (o 9)(j 5))).
 { eapply (ArithmeticRankStampRequest.at_sorted G Y n D product (o 9)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(j 4)(j 5));
   [field M|field innerP|apply and_intro;field innerP|].
   apply or_right,or_right,and_intro;[apply eq_reflexivity|apply and_intro;[field grades|apply and_intro;[field grades|field outerM]]]. }
 apply and_intro;[exact match0|eapply replace_operator;[exact M|exact outer|]].
 eapply (ArithmeticOriginalApplicationBody.payload_equal G X n D (app f x)(app f x)(j 5)(o 9));[apply eq_reflexivity|apply symmetry;exact match0|field innerM].
Qed.

Theorem open_operator G X S1 n D f x y T o Z (M:derives G (ready X))(I:derives G (frame S1 X))
 (outer:derives G (orig X n D (app f x)y T o))
 (go:forall K g j,mv G K g->derives K (orig (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(pi(rn g(o 0))(rn g(o 1)))j)->
 derives K (Eq (rn g(o 9))(j 5))->derives K (orig (ren g X)(rn g n)(rn g D)(app(rn g f)(rn g x))(rn g y)(rn g T)(insert (act g o)(label j)Zero))->
 derives K (rename_formula g Z)):derives G Z.
Proof.
 pose (original:=and_left _ _ _ outer).
 eapply (ArithmeticOriginalApplicationOccurrences.original G X S1 n D f x (pi(o 0)(o 1)));[exact M|exact I| |field original|].
 - exact (ArithmeticFusedZeroHead.first G (obs X) AppNode n (app f x)y (and_left _ _ _ M)(and_left _ _ _ original)).
 - intros K g j m inner;rewrite ArithmeticBinaryConstructors.binary_rename in inner.
   pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
   pose proof (m _ outer) as source;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in source.
   pose (both:=match_operator K (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g y)(rn g T)(act g o)j mm source inner).
   eapply (go K g j m);[exact inner|eapply and_left;exact both|eapply and_right;exact both].
Qed.
End ArithmeticFusedSelectedSpine.
Print Assumptions ArithmeticFusedSelectedSpine.open_operator.
