(** Choose the source application and the classifier's substitution label
    together. Both marked children come from the very application typing
    whose decoration is copied into the generated classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceProductTyping
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticRankStampChildren ArithmeticRankStampGrade
 ArithmeticOriginalApplicationOccurrences ArithmeticOriginalApplicationBody ArithmeticFusedSymbolicClassifierStamp ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSelectedClassifier ArithmeticFusedSelectedObserver
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticRankedRedexProgram ArithmeticCallSyntax.
Module ArithmeticFusedSelectedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation formed:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation marked:=ArithmeticFusedSymbolicClassifierStamp.marked. Local Abbreviation slots:=ArithmeticFusedSymbolicClassifierRank.slots.
Local Abbreviation owners:=ArithmeticFusedSelectedClassifier.owners. Local Abbreviation ask:=ArithmeticFusedSelectedObserver.output.
Local Abbreviation sweep:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation app:=(binary TApp). Local Abbreviation env:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Definition label (s:fs):=ArithmeticRankedRedexProgram.app_stamp (s 5)(s 10)(s 12).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition mark_origin G X S1 n D A fn x c a i b j o
 (M:derives G (ready X))(I:derives G (frame S1 X))(p:derives G (formed (obs X)n D A (app fn x)c a i b j))
 (source:derives G (orig X (Succ n)(env D A)fn x (sort b)o)):
 derives G (And (Eq (o 5)Zero)(marked X n D A (app fn x)i (label o)Zero)).
Proof.
 pose (entry:=and_right _ _ _ (and_right _ _ _ source)).
 assert (grade:derives G (Eq (o 5)Zero)).
 { eapply (ArithmeticOriginalApplicationBody.grade G X (Succ n) (env D A) fn x (sort b) o b);
   [exact M|exact source|apply or_right,and_intro;apply eq_reflexivity]. }
 assert (payload0:derives G (payload X (Succ n)(env D A)(app fn x)Zero (label o)Zero)).
 { eapply ArithmeticOriginalApplicationBody.payload_equal;[apply eq_reflexivity|exact grade|eapply and_left;eapply and_right;exact entry]. }
 apply and_intro;[exact grade|apply and_intro;[exact payload0|]].
 eapply ArithmeticSelectedStampWitness.choose;[do 2 eapply and_right;exact payload0|apply zero| |apply zero|].
 - eapply (ArithmeticRankStampChildren.num_width _ _ _ _ 1);field p.
 - eapply (ArithmeticSelectedDeclarationHead.introduce _ _ _ _ _ _ _ a);[exact I|field p|apply and_intro;field p].
Defined.

Definition choose G X S1 n D A fn x c a i b j Z
 (M:derives G (ready X))(I:derives G (frame S1 X))(p:derives G (formed (obs X)n D A (app fn x)c a i b j))
 (go:forall J f o,mv G J f->derives J (orig (ren f X)(Succ(rn f n))(env (rn f D)(rn f A))(rn f fn)(rn f x)(sort(rn f b))o)->
  derives J (Eq (o 5)Zero)->derives J (marked (ren f X)(rn f n)(rn f D)(rn f A)(app(rn f fn)(rn f x))(rn f i)(label o)Zero)->
  derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticOriginalApplicationOccurrences.original G X S1 (Succ n)(env D A) fn x (sort b));[exact M|exact I|field p|field p|].
 intros J f o m source;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in source.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ p) as comp;rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in comp.
 pose proof (m _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii.
 pose (both:=mark_origin J (ren f X) _ (rn f n)(rn f D)(rn f A)(rn f fn)(rn f x)(rn f c)(rn f a)(rn f i)(rn f b)(rn f j)o mm ii comp source).
 eapply (go J f o m);[exact source|eapply and_left;exact both|eapply and_right;exact both].
Qed.

Theorem at_firing G X S1 D A fn x c a i b j p s r old d P previous new extra Z
 (M:derives G (ready X))(I:derives G (frame S1 X))(form:derives G (formed (obs X)(s 1) D A (app fn x)c a i b j))
 (F:sweep G p old s d r P)(domain:derives G (Eq i(s 7)))(run:adv G (s 1)(app fn x)(r 6)previous new)
 (go:forall J f o,mv G J f->derives J (orig (ren f X)(Succ(rn f(s 1)))(env(rn f D)(rn f A))(rn f fn)(rn f x)(sort(rn f b))o)->
   derives J (Eq (o 5) Zero)->forall W R C T,ask J
   (slots (ren f X)(act f p)(act f s)(act f r)(rn f d)(app(rn f fn)(rn f x))(label o)Zero(rn f new)W R C T)
   (owners (ren f X)(act f p))(rn f extra)(rename_formula f Z)):derives G Z.
Proof.
 eapply (choose G X S1 (s 1) D A fn x c a i b j Z M I form);intros J f o m source grade stamp.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose (F0:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m F).
 pose proof (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m run) as developed.
 rewrite ArithmeticBinaryConstructors.binary_rename in developed.
 eapply (ArithmeticFusedSelectedClassifier.at_firing J (ren f X)(rn f D)(rn f A)(app(rn f fn)(rn f x))(rn f i)(label o)Zero
  (act f p)(act f s)(act f r) old (rn f d) _ (rn f previous)(rn f new)(rn f extra)).
 - exact mm.
 - exact F0.
 - exact stamp.
 - exact (m _ domain).
 - exact developed.
 - exact (go J f o m source grade).
Qed.
End ArithmeticFusedSelectedApplication.
Print Assumptions ArithmeticFusedSelectedApplication.at_firing.
