(** The complete decorated parallel pass is deterministic, including the
    fresh lambda and every field of its substituted result. The two actual
    observers may have different storage bounds and raw syntax tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticStampCopyProgram ArithmeticRankedRedexProgram ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassComparisonSyntax ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassAgreementNodes ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedPassFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases.ArithmeticLiftedPassCases ArithmeticLiftedPassComparisonSyntax.ArithmeticLiftedPassComparisonSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation obs:=ArithmeticLiftedPassAgreementEffects.observers.
Local Ltac actions:=repeat first [rewrite ArithmeticArgumentPruning.unary_rename|rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticCallSyntax.pair_rename].
Lemma source_ren k s f:rn f (source k s)=source k (ren f s).
Proof. destruct k as [[]|[]|[]|];cbn [source];actions;reflexivity. Qed.
Lemma old_ren k s f:rn f (old k s)=old k (ren f s).
Proof. destruct k as [[]|[]|[]|];cbn [old ArithmeticRankedRedexProgram.binder_stamp ArithmeticRankedRedexProgram.app_stamp];actions;reflexivity. Qed.
Lemma dest_ren k s f:rn f (dest k s)=dest k (ren f s).
Proof. destruct k as [[]|[]|[]|];cbn [dest ArithmeticWorkerBodyParallelProgram.rigid];actions;reflexivity. Qed.
Lemma label_ren k s f:rn f (label k s)=label k (ren f s).
Proof. destruct k as [[]|[]|[]|];cbn [label ArithmeticRankedRedexProgram.binder_stamp ArithmeticRankedRedexProgram.app_stamp];actions;reflexivity. Qed.
Lemma seen_ren p n t l u a f:rename_formula f (seen p n t l u a)=seen (ren f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a).
Proof. unfold seen;rewrite ArithmeticLiftedPassProgram.fact_ren;reflexivity. Qed.
Lemma observations_ren p k s f:rename_formula f (observations p k s)=observations (ren f p) k (ren f s).
Proof. destruct k as [[]|[]|[]|];cbn [observations first second actual_copy beta_op rename_formula];try reflexivity;unfold first,second,actual_copy,beta_op;repeat rewrite seen_ren;try rewrite ArithmeticStampCopyProgram.copied_rename,ArithmeticCheckerFacts.fact_rename;cbn [function function_label depth ArithmeticWorkerBodyParallelProgram.rigid ArithmeticRankedRedexProgram.binder_stamp];actions;reflexivity. Qed.
Definition other_row G p n t l u a v b i s (M:derives G (obs p))(I:derives G (prior p t))(R:derives G (seen (other p) n t l v b))
 (n0:derives G (Eq (s 0) n))(t0:derives G (Eq (source i s) t))(l0:derives G (Eq (old i s) l))(u0:derives G (Eq (dest i s) u))(a0:derives G (Eq (label i s) a))(L:derives G (observations p i s)):derives G (equal u a v b).
Proof.
 eapply (ArithmeticLiftedPassCases.invert G (other p) n t l v b);[eapply and_left;eapply and_right;exact M|exact R|].
 intros K f m j r n1 t1 l1 v1 b1 RR;pose proof (m _ M) as mm;rewrite ArithmeticLiftedPassAgreementEffects.observers_ren in mm;pose proof (m _ I) as ii;rewrite prior_ren in ii;pose proof (m _ L) as ll;rewrite observations_ren in ll.
 pose proof (m _ n0) as nn;pose proof (m _ t0) as tt;pose proof (m _ l0) as ee;pose proof (m _ u0) as uu;pose proof (m _ a0) as aa;cbn [rename_formula] in nn,tt,ee,uu,aa;rewrite source_ren in tt;rewrite old_ren in ee;rewrite dest_ren in uu;rewrite label_ren in aa.
 assert (V:derives K (equal (dest i (ren f s))(label i (ren f s))(dest j r)(label j r))) by (eapply (ArithmeticLiftedPassAgreementNodes.compare K (ren f p)(rn f t));[exact mm|exact ii|exact tt|eapply transitivity;[exact nn|apply symmetry;exact n1]|eapply transitivity;[exact tt|apply symmetry;exact t1]|eapply transitivity;[exact ee|apply symmetry;exact l1]|exact ll|exact RR]).
 apply and_intro;[eapply transitivity;[apply symmetry;exact uu|eapply transitivity;[eapply and_left;exact V|exact v1]]|eapply transitivity;[apply symmetry;exact aa|eapply transitivity;[eapply and_right;exact V|exact b1]]].
Defined.
Definition pair G p n t l u a v b (M:derives G (obs p))(I:derives G (prior p t))(L:derives G (seen p n t l u a))(R:derives G (seen (other p) n t l v b)):derives G (equal u a v b).
Proof.
 eapply (ArithmeticLiftedPassCases.invert G p n t l u a);[do 2 eapply and_left;exact M|exact L|].
 intros K f m i s en et el eu ea data;pose proof (m _ M) as mm;rewrite ArithmeticLiftedPassAgreementEffects.observers_ren in mm;pose proof (m _ I) as ii;rewrite prior_ren in ii;pose proof (m _ R) as rr;rewrite seen_ren in rr.
 exact (other_row K (ren f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f v)(rn f b) i s mm ii rr en et el eu ea data).
Defined.
Definition at_row G p t (M:derives G (obs p))(I:derives G (prior p t)):derives G (row p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose proof (push 6 (width p) G _ M) as mm;unfold raise in mm;rewrite ArithmeticLiftedPassAgreementEffects.observers_ren in mm.
 pose proof (push 6 (width p) G _ I) as ii;unfold raise in ii;rewrite prior_ren in ii.
 eapply pair;[do 2 apply under;exact mm|do 2 apply under;exact ii|apply under,here|apply here].
Defined.
Theorem agree G p n t l u a v b (M:derives G (obs p))(L:derives G (seen p n t l u a))(R:derives G (seen (other p) n t l v b)):derives G (equal u a v b).
Proof.
 assert (all:derives G (All (ArithmeticLiftedPassComparisonSyntax.property p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|];apply all_intro,imp_intro.
   eapply at_row;[pose proof (renaming _ _ S M) as mm;rewrite ArithmeticLiftedPassAgreementEffects.observers_ren in mm;apply under;exact mm|unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite ArithmeticLiftedPassComparisonSyntax.property_ren;apply here]. }
 pose proof (all_elim G _ t all) as r;rewrite property_inst in r;exact (use G p n t l u a v b r L R).
Qed.
End ArithmeticLiftedPassFunctionality.
Print Assumptions ArithmeticLiftedPassFunctionality.agree.
