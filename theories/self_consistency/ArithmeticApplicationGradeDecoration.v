(** Choose a single label for an original normal application. The argument
    label has the domain grade in its typing rule, and the parent has that
    rule's codomain grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticMaximumFunctionality ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankedLookupInterfaces ArithmeticRankedRedexProgram ArithmeticRankStampChildren ArithmeticSelectedDeclarationHead ArithmeticFusedZeroHead
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampSynthesis ArithmeticSelectedStampInduction ArithmeticSelectedStampTyping
 ArithmeticSelectedStampJoins ArithmeticSelectedStampBranches ArithmeticSourceModelWitnesses.
Module ArithmeticApplicationGradeDecoration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation code:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Abbreviation node:=ArithmeticBinaryConstructors.AppNode.
Definition typed X n D f x T A B a i b j:=And (norm (obs X) n (app f x))
 (And (typing (obs X) n D (app f x) T)(And (typing (obs X) n D f (pi A B))
 (And (typing (obs X) n D x A)(grades (obs X) n D A B a i b j)))).
Lemma typed_ren X n D f x T A B a i b j g:rename_formula g (typed X n D f x T A B a i b j)=
 typed (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)(rn g A)(rn g B)(rn g a)(rn g i)(rn g b)(rn g j).
Proof. unfold typed;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,!typing_rename,ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition marked X n D f x i j v l h r z:=And (view (Succ i) j v)(And (payload X n D (app f x) j (code j l r) Zero)
 (And (payload X n D f v l h)(payload X n D x i r z))).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition label G X n D f x T A B a i b j v l h r z (M:derives G (ready X))
 (T0:derives G (typed X n D f x T A B a i b j)) (V:derives G (view (Succ i) j v))
 (L:derives G (payload X n D f v l h)) (R:derives G (payload X n D x i r z)):derives G (marked X n D f x i j v l h r z).
Proof.
 pose proof (and_left _ _ _ T0) as nf;pose proof (ArithmeticFusedZeroHead.children G (obs X) node n f x (and_left _ _ _ M) nf) as children.
 assert (g:derives G (grades (obs X) n D A B a i b j)) by get T0.
 apply and_intro;[exact V|apply and_intro;[|apply and_intro;assumption]].
 eapply (ArithmeticSelectedStampBranches.application_at G X n D f x T j l r v i h z);
 [exact M|get T0|exact (ArithmeticRankStampChildren.num_width _ _ _ _ 1 (and_right _ _ _ (and_right _ _ _ g)))|eapply and_left;exact children|exact L|exact R|get V|get V].
Qed.
Definition selected G X S1 n D f x T A B a i b j v Z (M:derives G (ready X)) (I:derives G (frame S1 X))
 (T0:derives G (typed X n D f x T A B a i b j)) (V:derives G (view (Succ i) j v))
 (go:forall K g l h r z,ext G K g->derives K (marked (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g i)(rn g j)(rn g v) l h r z)->derives K (rename_formula g Z)):derives G Z.
Proof.
 pose proof (and_left _ _ _ M) as mm;pose proof (and_left _ _ _ T0) as nf.
 assert (gg:derives G (grades (obs X) n D A B a i b j)) by get T0.
 eapply (ArithmeticSelectedStampJoins.pair G X n D f v n D x i).
 - eapply (ArithmeticSelectedStampTyping.function _ X (Succ f) n D f A B a i b j v);[|apply reflexive|
 exact (ArithmeticFusedZeroHead.first G (obs X) node n f x mm nf)|get T0|eapply and_left;exact gg|eapply and_right;exact gg|exact V].
   unfold ArithmeticSelectedStampInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;
   exact (ArithmeticDomainDeductions.fresh_all G _ (ArithmeticSelectedStampSynthesis.rows G X S1 M I)).
 - eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 _ _ _ A a);[exact M|exact I|exact (ArithmeticFusedZeroHead.second G (obs X) node n f x mm nf)|get T0|eapply and_left;exact gg].
 - intros K g m l h r z ll rr;eapply (go K g l h r z m).
   eapply label;[pose proof (m _ M) as q;rewrite ArithmeticSelectedStampLeaves.ready_ren in q;exact q|
   pose proof (m _ T0) as q;rewrite typed_ren in q;exact q|pose proof (m _ V) as q;rewrite ArithmeticMaximumFunctionality.view_rename in q;exact q|exact ll|exact rr].
Qed.
End ArithmeticApplicationGradeDecoration.
Print Assumptions ArithmeticApplicationGradeDecoration.selected.
