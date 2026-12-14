(** Invert the original normalized argument typing when the replacement is
    a lambda. Its actual classifier selects the formation witnesses used by
    both the stored label and the variable declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticLambdaClassifierComponents ArithmeticSourceBinderOffsets ArithmeticLambdaGradeDecoration ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection.
Module ArithmeticOriginalLambdaArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation actual:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation product:=ArithmeticLambdaCallOrigin.input.
Local Abbreviation mark:=ArithmeticLambdaCallOrigin.origin.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition args (n D A C c cv a i b j:term) (k:nat):=match k with 0=>n|1=>D|2=>A|3=>C|4=>c|5=>cv|6=>a|7=>i|8=>b|_=>j end.
Definition basis X n D A t C c cv a i b j:=product X (args n D A C c cv a i b j) t.
Definition extracted G X n D T c cv A t Z:=forall K f C a i b j,ext G K f->
 derives K (Eq (rn f T)(pi (rn f A) C))->derives K (basis (ren f X)(rn f n)(rn f D)(rn f A)(rn f t) C (rn f c)(rn f cv) a i b j)->derives K (rename_formula f Z).
Definition at_classifier G X n D x T c cv A t C Z (M:derives G (ready X)) (I:derives G (actual (obs X) n D x T c cv))
 (E:derives G (Eq x (lam A t))) (F:derives G (Eq T (pi A C))) (go:extracted G X n D T c cv A t Z):derives G Z.
Proof.
 pose proof (and_left _ _ _ I) as xx;pose proof (and_left _ _ _ (and_right _ _ _ I)) as tt;pose proof (and_right _ _ _ (and_right _ _ _ I)) as nv.
 assert (N:derives G (norm (obs X) n (lam A t))) by (eapply ArithmeticFactTransport.transport;[|eapply and_right;exact xx];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact E]).
 assert (TX:derives G (typing (obs X) n D (lam A t) T)) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact xx];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact E]).
 eapply (ArithmeticLambdaClassifierComponents.at_product G (obs X) n D A t T C c cv);[eapply and_left;exact M|exact N|exact TX|eapply and_right;exact tt|eapply and_left;exact tt|exact nv|exact F|].
 intros J f a i b j m components;pose proof (m _ F) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (m _ I) as inp;rewrite ArithmeticSourceBinderOffsets.input_ren in inp.
 pose proof (m _ TX) as tx;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in tx.
 eapply (go _ f (rn f C) a i b j m eq).
 pose proof (and_left _ _ _ (and_right _ _ _ inp)) as st;pose proof (and_right _ _ _ (and_right _ _ _ inp)) as num.
 apply and_intro;[apply and_intro;[exact num|apply and_intro;[|exact components]]|apply and_intro;[|apply and_intro;[|exact num]]].
 - eapply ArithmeticFactTransport.transport;[|exact tx];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact eq].
 - eapply ArithmeticFactTransport.transport;[|eapply and_right;exact st];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact eq].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;exact st];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact eq].
Qed.
Theorem extract G X n D x T c cv A t Z (M:derives G (ready X)) (I:derives G (actual (obs X) n D x T c cv))
 (E:derives G (Eq x (lam A t))) (go:extracted G X n D T c cv A t Z):derives G Z.
Proof.
 pose proof (and_left _ _ _ I) as xx.
 assert (N:derives G (norm (obs X) n (lam A t))) by (eapply ArithmeticFactTransport.transport;[|eapply and_right;exact xx];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact E]).
 assert (TY:derives G (typing (obs X) n D (lam A t) T)) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact xx];repeat first [split|exact Datatypes.tt|apply eq_reflexivity|exact E]).
 eapply (ArithmeticLambdaClassifierComponents.choose G (obs X) n D A t T);[eapply and_left;exact M|exact N|exact TY|].
 intros J f C m eq;pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply (at_classifier J (ren f X)(rn f n)(rn f D)(rn f x)(rn f T)(rn f c)(rn f cv)(rn f A)(rn f t) C);
 [pose proof (m _ M) as h;rewrite ArithmeticSelectedStampLeaves.ready_ren in h;exact h|
 pose proof (m _ I) as h;rewrite ArithmeticSourceBinderOffsets.input_ren in h;exact h|exact e|exact eq|].
 intros K g B a i b j h eb pp;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !ArithmeticEquality.rename_term_comp in eb;rewrite ren_comp,!ArithmeticEquality.rename_term_comp in pp.
 exact (go _ _ B a i b j (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h) eb pp).
Qed.
End ArithmeticOriginalLambdaArgument.
Print Assumptions ArithmeticOriginalLambdaArgument.extract.
