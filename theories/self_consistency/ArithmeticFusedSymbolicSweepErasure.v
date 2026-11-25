(** A full decorated greedy pass has the same raw output as every accepting
    ordinary observation on its input. No rank or normalization assumption
    is imposed on the decoration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticLiftedPassProgram
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassFunctionality ArithmeticParallelPassObservation ArithmeticParallelPassNodeView
 ArithmeticParallelPassNodeAgreement ArithmeticParallelPassUniquenessSyntax ArithmeticFusedHigherUnitLeaf ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedSymbolicSweepErasureSyntax ArithmeticFusedSymbolicSweepErasureNodes.
Module ArithmeticFusedSymbolicSweepErasure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicSweepErasureSyntax.ArithmeticFusedSymbolicSweepErasureSyntax
 ArithmeticFusedSymbolicSweepErasureNodes.ArithmeticFusedSymbolicSweepErasureNodes.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation data:=ArithmeticLiftedPassCases.observations.
Definition prepared (p q:fs):=And (tables p)(And (raw (p 3)(p 2)(Succ(p 3)))(frame q)).
Lemma prepared_ren p q f:rename_formula f (prepared p q)=prepared (ren f p)(ren f q).
Proof. unfold prepared,tables;cbn [rename_formula];rewrite ArithmeticLiftedPassProgram.model_ren,ArithmeticCheckerFacts.model_rename,ArithmeticParallelPassObservation.frame_rename;reflexivity. Qed.
Definition depth_at G q n m t v (eq:derives G (Eq n m))(H:derives G (obs q n t v)):derives G (obs q m t v).
Proof.
 pose proof (eq_subst G n m (obs (ren S q)(Var 0)(shift_term t)(shift_term v)) eq) as tr.
 unfold inst in tr;rewrite !ArithmeticParallelPassObservation.obs_subst in tr;cbn [subst_term replace_zero] in tr;rewrite !instantiate_shift_term in tr.
 rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext _ q _ _ _ (fun i=>instantiate_shift_term n (q i))),
   (ArithmeticParallelPassUniquenessSyntax.obs_ext _ q _ _ _ (fun i=>instantiate_shift_term m (q i))) in tr;exact (tr H).
Defined.
Definition binary_row G p q k (s:fs) v (nk:binary_kind k)(M:derives G (prepared p q))(ih:derives G (prior p q (source k s)))
 (D:derives G (data p k s))(O:derives G (obs q (s 0)(source k s) v)):derives G (Eq (dest k s) v).
Proof.
 assert (o:derives G (obs q (s 0)(binary (tag (node k))(s 1)(s 2)) v)) by (destruct k as [a|[]|a|];try destruct nk;exact O).
 eapply (ArithmeticParallelPassNodeAgreement.open_view G q (node k)(s 0)(s 1)(s 2)v);[exact (ArithmeticParallelPassNodeView.node G q _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ M)) o)|].
 intros J f mv x y h;pose proof (mv _ M) as mm;rewrite prepared_ren in mm.
 pose proof (mv _ ih) as ii;rewrite prior_ren,ArithmeticLiftedPassFunctionality.source_ren in ii.
 pose proof (mv _ D) as rr;rewrite ArithmeticLiftedPassFunctionality.observations_ren in rr.
 cbn [rename_formula];rewrite ArithmeticLiftedPassFunctionality.dest_ren.
 exact (at_children J (ren f p)(ren f q)(ren f s) k (rn f v) x y nk (and_left _ _ _ (and_right _ _ _ mm))(and_right _ _ _ (and_right _ _ _ mm)) ii rr h).
Defined.
Definition point_at G p q n t l u a v (M:derives G (prepared p q))(ih:derives G (prior p q t))
 (L:derives G (seen p n t l u a))(R:derives G (obs q n t v)):derives G (Eq u v).
Proof.
 eapply (ArithmeticLiftedPassCases.invert G p n t l u a);[eapply and_left;exact M|exact L|].
 intros J f mv k s en es el eu ea dr;pose proof (mv _ M) as mm;rewrite prepared_ren in mm.
 pose proof (mv _ ih) as ii;rewrite prior_ren in ii.
 pose proof (mv _ R) as rr;rewrite ArithmeticParallelPassObservation.obs_rename in rr.
 pose (ord:=depth_at J (ren f q) (rn f n)(s 0)(source k s)(rn f v) (symmetry _ _ _ en)
  (ArithmeticParallelPassNodeAgreement.input J (ren f q)(rn f n)(rn f t)(source k s)(rn f v)(symmetry _ _ _ es) rr)).
 cbn [rename_formula];eapply transitivity;[apply symmetry;exact eu|].
 assert (here_ih:derives J (prior (ren f p)(ren f q)(source k s))) by
  (eapply ArithmeticPrefixRules.restrict;[exact ii|eapply left_equality;[apply symmetry;exact es|apply reflexive]]).
 destruct k as [h|h|h|];[exact (ArithmeticFusedHigherUnitLeaf.stationary J h (ren f q)(s 0)(s 1)(rn f v)(and_right _ _ _ (and_right _ _ _ mm)) ord)|..].
 all:eapply binary_row;[exact I|exact mm|exact here_ih|exact dr|exact ord].
Defined.
Definition at_row G p q t (M:derives G (prepared p q))(ih:derives G (prior p q t)):derives G (row p q t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose proof (push 5 (width p q) G _ M) as mm;unfold raise in mm;rewrite prepared_ren in mm.
 pose proof (push 5 (width p q) G _ ih) as ii;unfold raise in ii;rewrite prior_ren in ii.
 eapply point_at;[do 2 apply under;exact mm|do 2 apply under;exact ii|apply under,here|apply here].
Defined.
Theorem agree G p q n t l u a v (M:derives G (prepared p q))(L:derives G (seen p n t l u a))(R:derives G (obs q n t v)):derives G (Eq u v).
Proof.
 assert (whole:derives G (All (property p q))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|];apply all_intro,imp_intro.
   eapply at_row;[pose proof (renaming _ _ S M) as mm;rewrite prepared_ren in mm;apply under;exact mm|unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren;apply here]. }
 pose proof (all_elim G _ t whole) as r;rewrite property_inst in r;exact (use G p q n t l u a v r L R).
Qed.
End ArithmeticFusedSymbolicSweepErasure.
Print Assumptions ArithmeticFusedSymbolicSweepErasure.agree.
