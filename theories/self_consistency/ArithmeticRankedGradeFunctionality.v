(** The actual term and its stamp determine the root grade across independent
    rank graphs, caps and depths. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformStampObservers ArithmeticUniformRankedNodes.
Module ArithmeticRankedGradeFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Definition shapes G k j s u (T:derives G (Eq (source k s)(source j u))) (L:derives G (Eq (stamp k s)(stamp j u))):derives G (Eq (grade k s)(grade j u)).
Proof.
 destruct k as [[]|[]|[]],j as [[]|[]|[]];
 first [exact L|exact (ArithmeticPairDeductions.first _ _ _ _ _ L)|
 exact (ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ L))|
 apply false_elim; eapply ArithmeticTreeDeductions.unary_distinct;[|exact T];discriminate].
Qed.
Definition against G q d n t l g h k s (M:derives G (model_at q)) (R:derives G (entry q d n t l g h))
 (T:derives G (Eq (source k s) t)) (L:derives G (Eq (stamp k s) l)):derives G (Eq (grade k s) g).
Proof.
 eapply (invert G q d n t l g h);[exact M|exact R|];intros K f m j u B ed en et el eg eh c dat.
 pose proof (m _ T) as tt0;pose proof (m _ L) as ll;cbn [rename_formula] in tt0,ll|-*.
 rewrite ArithmeticRankStampShiftFrame.source_rename in tt0;rewrite ArithmeticRankStampShiftFrame.stamp_rename in ll;rewrite ArithmeticRankStampShiftFrame.grade_rename.
 eapply transitivity;[|exact eg];eapply shapes;[eapply transitivity;[exact tt0|apply symmetry;exact et]|eapply transitivity;[exact ll|apply symmetry;exact el]].
Qed.
Theorem unique G p q d n e m t l g h v w (P:derives G (model_at p)) (Q:derives G (model_at q))
 (H:derives G (entry p d n t l g h)) (I:derives G (entry q e m t l v w)):derives G (Eq g v).
Proof.
 eapply (invert G p d n t l g h);[exact P|exact H|];intros K f mv k s B ed en et el eg eh c dat.
 pose proof (mv _ Q) as mm;unfold model_at in mm;rewrite model_rename in mm.
 pose proof (mv _ I) as rr;unfold entry in rr;rewrite fact_rename in rr.
 cbn [rename_formula];eapply transitivity;[apply symmetry;exact eg|].
 exact (against K (ren f q)(rn f e)(rn f m)(rn f t)(rn f l)(rn f v)(rn f w) k s mm rr et el).
Qed.
Theorem uniform G p q d n e m t l g h v w (P:derives G (ArithmeticUniformStampObservers.models p))(Q:derives G (ArithmeticUniformStampObservers.models q))
 (H:derives G (ArithmeticUniformStampObservers.row p d n t l g h))(I:derives G (ArithmeticUniformStampObservers.row q e m t l v w)):derives G (Eq g v).
Proof. eapply (unique G (ArithmeticUniformRankedNodes.pars p)(ArithmeticUniformRankedNodes.pars q));[eapply and_left;eapply and_right;exact P|eapply and_left;eapply and_right;exact Q|eapply and_left;exact H|eapply and_left;exact I]. Qed.
End ArithmeticRankedGradeFunctionality.
Print Assumptions ArithmeticRankedGradeFunctionality.uniform.
