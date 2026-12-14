(** Start two occurrence traces at one actual normalized application rule.
    The two source stamps, the product components and their grades all belong
    to this same typing in the specified declaration context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingShiftSetup ArithmeticMaximumFunctionality ArithmeticNormalizedApplicationOrigin ArithmeticApplicationGradeDecoration ArithmeticFusedZeroHead ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOriginalApplicationOccurrences.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inputs S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation typed:=ArithmeticApplicationGradeDecoration.typed.
Local Abbreviation marked:=ArithmeticApplicationGradeDecoration.marked.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition origin X n D f x T (s:fs):=And (typed X n D f x T (s 0)(s 1)(s 2)(s 3)(s 4)(s 5))
 (And (parts (obs X) n D f x T (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8))
 (marked X n D f x (s 3)(s 5)(s 9)(s 10)(s 11)(s 12)(s 13))).
Lemma marked_ren X n D f x i j v l h r z g:rename_formula g (marked X n D f x i j v l h r z)=marked (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g i)(rn g j)(rn g v)(rn g l)(rn g h)(rn g r)(rn g z).
Proof. unfold marked;cbn [rename_formula];rewrite ArithmeticMaximumFunctionality.view_rename,!payload_ren,ArithmeticBinaryConstructors.binary_rename;unfold ArithmeticRankedRedexProgram.app_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma origin_ren X n D f x T s g:rename_formula g (origin X n D f x T s)=origin (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)(rs g s).
Proof. unfold origin;cbn [rename_formula];rewrite ArithmeticApplicationGradeDecoration.typed_ren,ArithmeticNormalizedApplicationOrigin.parts_ren,marked_ren;reflexivity. Qed.
Definition chosen G X S1 n D f x T A B ca i cb j t h b v Z (M:derives G (ready X))(I:derives G (inputs S1 X))
 (D0:derives G (typed X n D f x T A B ca i cb j))(P:derives G (parts (obs X) n D f x T A B ca i cb j t h b))(V:derives G (view (Succ i) j v))
 (go:forall K g s,ext G K g->derives K (origin (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T) s)->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticApplicationGradeDecoration.selected G X S1 n D f x T A B ca i cb j v);[exact M|exact I|exact D0|exact V|].
 intros K g l a r z mv E;pose (s:=fun i0=>nth i0 [rn g A;rn g B;rn g ca;rn g i;rn g cb;rn g j;rn g t;rn g h;rn g b;rn g v;l;a;r;z] Zero);eapply (go K g s mv);apply and_intro;[pose proof (mv _ D0) as d;rewrite ArithmeticApplicationGradeDecoration.typed_ren in d;exact d|apply and_intro;[pose proof (mv _ P) as e;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren in e;exact e|exact E]].
Defined.
Definition at_rule G X S1 n D f x T A B ca i cb j t h b Z (M:derives G (ready X))(I:derives G (inputs S1 X))
 (N:derives G (norm (obs X) n (app f x)))(Y:derives G (typ (obs X) n D (app f x) T))(P:derives G (parts (obs X) n D f x T A B ca i cb j t h b))
 (go:forall K g s,ext G K g->derives K (origin (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T) s)->derives K (rename_formula g Z)):derives G Z.
Proof.
 assert (D0:derives G (typed X n D f x T A B ca i cb j)) by (unfold typed,ArithmeticRankedLookupInterfaces.grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first [exact N|exact Y|get P|apply and_intro]).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (Succ i) j)| |].
 - eapply (chosen _ X S1 n D f x T A B ca i cb j t h b j);[apply under;exact M|apply under;exact I|apply under;exact D0|apply under;exact P|apply and_intro;[apply here|apply and_intro;[apply reflexive|apply or_right,eq_reflexivity]]|].
   intros K g s m;eapply go;intros U u;apply m,under;exact u.
 - eapply (chosen _ X S1 n D f x T A B ca i cb j t h b (Succ i));[apply under;exact M|apply under;exact I|apply under;exact D0|apply under;exact P|apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticCallBounds.forget_successor,here|apply or_left,eq_reflexivity]]|].
   intros K g s m;eapply go;intros U u;apply m,under;exact u.
Defined.
Theorem original G X S1 n D f x T Z (M:derives G (ready X))(I:derives G (inputs S1 X))(N:derives G (norm (obs X) n (app f x)))(Y:derives G (typ (obs X) n D (app f x) T))
 (go:forall K g s,ext G K g->derives K (origin (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T) s)->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticNormalizedApplicationOrigin.observe G (obs X) n D f x T);[eapply and_left;exact M|exact Y|exact (ArithmeticFusedZeroHead.second G (obs X) AppNode n f x (and_left _ _ _ M) N)|].
 intros J g A B ca i cb j t h b m P;pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (m _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii.
 pose proof (m _ N) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nn;pose proof (m _ Y) as yy;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in yy.
 eapply (at_rule J (ren g X)(ArithmeticTypingShiftSetup.rename_parameters g S1)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T) A B ca i cb j t h b _ mm ii nn yy P).
 intros K h0 s mv E;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ren_comp in E;unfold rn in E;repeat rewrite ArithmeticEquality.rename_term_comp in E.
 eapply (go K _ s (ArithmeticRankedOccurrenceInduction.compose G J K g h0 m mv));exact E.
Qed.
End ArithmeticOriginalApplicationOccurrences.
Print Assumptions ArithmeticOriginalApplicationOccurrences.original.
