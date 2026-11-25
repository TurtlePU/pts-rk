(** Initialize the selected product declaration and the actual lambda
    label together. The two component grades of this label can then be
    recovered at every occurrence of the variable in the original prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticLambdaClassifierComponents
 ArithmeticRankedLookupInterfaces ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport ArithmeticTypingShiftSetup ArithmeticTypingOffsetParameters
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticLambdaGradeDecoration
 ArithmeticSelectedProductRoot ArithmeticSelectedProductPrefix ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix.
Module ArithmeticLambdaCallOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticFreshProductGrades.ren.
Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation decl:=ArithmeticFreshProductGrades.decl.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation var:=(unary TVar).
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root.
Local Abbreviation marked:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation family:=ArithmeticSelectedDeclarationTransport.frame.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Definition input X (p:fs) t:=And (ArithmeticLambdaGradeDecoration.typed X (p 0)(p 1)(p 2) t (p 3)(p 4)(p 5)(p 6)(p 7)(p 8)(p 9))
 (And (nrm (obs X)(p 0)(decl p))(sorted (obs X)(p 0)(p 1)(decl p)(p 4)(p 5))).
Lemma input_ren X p t f:rename_formula f (input X p t)=input (ren f X)(act f p)(rn f t).
Proof. unfold input,decl;cbn [rename_formula];rewrite ArithmeticLambdaGradeDecoration.typed_ren,ArithmeticHereditaryNormalSyntax.normal_rename,sorted_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition origin X (p:fs) t U V l h r z:=And (root (prefixes X)(Succ(p 0))(ctx p) U V (p 4)(p 5)(p 6)(p 7)(p 8)(p 9))
 (marked X (p 0)(p 1)(p 2) t (p 5)(p 7)(p 9) l h r z).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition product G X p t (I:derives G (input X p t)):derives G (ArithmeticSelectedProductRoot.input (obs X) p).
Proof.
 pose proof (and_left _ _ _ I) as ty;pose proof (and_right _ _ _ (and_right _ _ _ ty)) as original;pose proof (and_left _ _ _ original) as cc.
 apply and_intro;[get I|apply and_intro;[get I|apply and_intro;apply and_intro;get cc]].
Qed.
Theorem initialize G X S1 p t B (M:derives G (ready X)) (I:derives G (frame S1 X)) (T:derives G (input X p t))
 (go:forall J f U V l h r z,ext G J f->derives J (origin (ren f X)(act f p)(rn f t) U V l h r z)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply (ArithmeticSelectedProductRoot.initialize G S1 (prefixes X)(obs X) p);[exact I|exact (product _ _ _ _ T)|].
 intros J f U V m start;pose proof (m _ T) as tt;rewrite input_ren in tt;pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii.
 eapply (ArithmeticLambdaGradeDecoration.construct J (ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S1));[exact mm|exact ii|eapply and_left;exact tt|].
 intros K g l h r z h0 label;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go K (fun i=>g(f i))(rn g U)(rn g V) l h r z (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h0));apply and_intro.
 - pose proof (h0 _ start) as st;rewrite ArithmeticSelectedProductRoot.root_ren in st;unfold ctx,decl,act in st|-*.
   rewrite !ArithmeticBinaryConstructors.binary_rename in st;repeat rewrite ArithmeticEquality.rename_term_comp in st.
   pose proof (f_equal prefixes (ren_comp X f g)) as same.
   change (ArithmeticTypingOffsetParameters.rename_parameters g (ArithmeticTypingOffsetParameters.rename_parameters f (prefixes X))=prefixes (ren (fun i=>g(f i)) X)) in same.
   rewrite same in st;cbn [rename_term] in st;rewrite ArithmeticEquality.rename_term_comp in st;exact st.
 - rewrite ren_comp in label;unfold act in label|-*;repeat rewrite ArithmeticEquality.rename_term_comp in label;exact label.
Qed.
Theorem at_call G X p t U V l h r z d E x A C a av b bv
 (M:derives G (ready X)) (O:derives G (origin X p t U V l h r z)) (L:derives G (pre (prefixes X)(Succ(p 0))(ctx p) d E))
 (T:derives G (typing (obs X)(Add (Succ(p 0)) d) E (var x)(pi A C))) (N:derives G (number (obs X) x d))
 (C0:derives G (grades (obs X)(Add (Succ(p 0)) d) E A C a av b bv)):
 derives G (And (Eq av (p 7))(Eq bv (p 9))).
Proof. eapply ArithmeticSelectedProductPrefix.matches;[get M|eapply and_left;exact O|exact L|exact T|exact N|exact C0]. Qed.
End ArithmeticLambdaCallOrigin.
Print Assumptions ArithmeticLambdaCallOrigin.initialize.
Print Assumptions ArithmeticLambdaCallOrigin.at_call.
