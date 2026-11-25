(** Choose the label of a typed normal lambda with the numeric domain and
    body grades of its actual product formation. Both child labels retain
    their lexical and free-variable certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticMaximumFunctionality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticLambdaClassifierComponents
 ArithmeticRankedRedexProgram ArithmeticRankStampChildren ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampSynthesis ArithmeticSelectedStampInduction ArithmeticSelectedStampTyping ArithmeticSelectedStampJoins
 ArithmeticSelectedStampBranches ArithmeticSourceModelWitnesses.
Module ArithmeticLambdaGradeDecoration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation origin:=ArithmeticLambdaClassifierComponents.source.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Definition typed X n D A body C c cv a av b bv:=And (number (obs X) c cv)
 (And (typing (obs X) n D (lam A body)(pi A C))(origin (obs X) n D A body C cv a av b bv)).
Lemma typed_ren X n D A t C c v a i b j f:rename_formula f (typed X n D A t C c v a i b j)=
 typed (ren f X)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f c)(rn f v)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold typed;cbn [rename_formula];rewrite number_rename,typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticLambdaClassifierComponents.source_ren;reflexivity. Qed.
Definition marked X n D A body cv av bv l h r j:=And (payload X n D (lam A body) cv (bind cv av l r)(Succ Zero))
 (And (payload X n D A Zero l h)(payload X (Succ n)(exd D A) body bv r j)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition label G X S1 n D A t C c cv a av b bv l h r j (M:derives G (ready X)) (I:derives G (frame S1 X))
 (T:derives G (typed X n D A t C c cv a av b bv)) (L:derives G (payload X n D A Zero l h)) (R:derives G (payload X (Succ n)(exd D A) t bv r j)):
 derives G (marked X n D A t cv av bv l h r j).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ T)) as org;pose proof (and_left _ _ _ org) as comp.
 apply and_intro;[|apply and_intro;assumption].
 eapply (ArithmeticSelectedStampBranches.binder_at G X S1 true n D A t A C (pi A C) cv av a l r Zero bv h j);
 [exact M|exact I|get T|get comp|apply and_intro;get comp|get org|eapply (ArithmeticRankStampChildren.num_width _ _ _ _ 1);get comp|
 eapply (ArithmeticRankStampChildren.num_width _ _ _ _ 1);get T|exact L|exact R|].
 pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (ArithmeticHereditaryNormalSetup.original_model G (obs X) (and_left _ _ _ M))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ comp)))) as mv.
 apply and_intro;get mv.
Qed.
Theorem construct G X S1 n D A t C c cv a av b bv Z (M:derives G (ready X)) (I:derives G (frame S1 X))
 (T:derives G (typed X n D A t C c cv a av b bv))
 (go:forall K f l h r j,ext G K f->derives K (marked (ren f X)(rn f n)(rn f D)(rn f A)(rn f t)(rn f cv)(rn f av)(rn f bv) l h r j)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ T)) as org;pose proof (and_left _ _ _ org) as comp.
 eapply (ArithmeticSelectedStampJoins.pair G X n D A Zero (Succ n)(exd D A) t bv).
 - eapply (ArithmeticSelectedStampTyping.top _ X (Succ A) n D A a);[|apply reflexive|get comp|get comp].
   unfold ArithmeticSelectedStampInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;
   exact (ArithmeticDomainDeductions.fresh_all G _ (ArithmeticSelectedStampSynthesis.rows G X S1 M I)).
 - eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 _ _ _ C b);[exact M|exact I|get org|get org|apply and_intro;get comp].
 - intros K f m l h r j L R;eapply (go K f l h r j m).
   rewrite ArithmeticBinaryConstructors.binary_rename in R.
   eapply label;[pose proof (m _ M) as q;rewrite ArithmeticSelectedStampLeaves.ready_ren in q;exact q|
   pose proof (m _ I) as q;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in q;exact q|
   pose proof (m _ T) as q;rewrite typed_ren in q;exact q|exact L|exact R].
Qed.
End ArithmeticLambdaGradeDecoration.
Print Assumptions ArithmeticLambdaGradeDecoration.construct.
