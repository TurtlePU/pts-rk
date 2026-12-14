(** An actual lifted pass on a zero-capped decoration fixes the raw term
    and its entire stamp. The observer can use a different table and depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticLiftedPassProgram
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicZeroSweepSyntax
 ArithmeticFusedSymbolicZeroSweepNodes ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicZeroSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicZeroSweepSyntax.ArithmeticFusedSymbolicZeroSweepSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation mapped:=ArithmeticRankedOccurrenceInduction.mapped.
Definition facts G p k s (F:data G k p s) K f (m:ext G K f):data K k (ren f p)(ren f s).
Proof. destruct k as [[]|[]|[]];cbn [data] in F|-*.
 1-2:pose proof (m _ F) as x;rewrite ArithmeticCheckerFacts.fact_rename in x;cbn [map] in x;rewrite ArithmeticRankStampShiftFrame.source_rename in x;exact x.
 all: destruct F as [a b];split;first [pose proof (m _ a) as x;unfold left,entry in x;rewrite ArithmeticRankedRedexProgram.fact_rename in x;exact x|
 pose proof (m _ b) as x;unfold right,entry in x;rewrite ArithmeticRankedRedexProgram.fact_rename in x;exact x].
Defined.
Definition prior G p k s (I:mapped G motive k p s) K f (m:ext G K f):mapped K motive k (ren f p)(ren f s).
Proof. destruct k as [v|v|v];[exact tt| |];destruct I as [a b];split;
 first [pose proof (m _ a) as x;change (derives K (rename_formula f (row p (s 0)(s 2)(s 4)))) in x;rewrite row_ren in x;exact x|
 pose proof (m _ b) as x;change (derives K (rename_formula f (row p (s 0)(s 3)(s 5)))) in x;rewrite row_ren in x;exact x].
Defined.
Definition local G p (M:derives G (model_at p))(L:derives G (tables (grid p))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g j B ed en et el eg eh tests F I R.
 apply build;intros K f N u a mv zero E.
 pose proof (mv _ L) as lm;unfold tables in lm;rewrite ArithmeticLiftedPassProgram.model_ren in lm.
 eapply (ArithmeticLiftedPassCases.invert K (grid (ren f p)) N (rn f t)(rn f l) u a);[exact lm|exact E|].
 intros J z mm v r time tr tag ur lab obs.
 pose (w:=fun i=>z(f i));pose (h:=ArithmeticRankedOccurrenceInduction.compose G K J f z mv mm).
 pose proof (h _ et) as eq;cbn [rename_formula] in eq;rewrite ArithmeticRankStampShiftFrame.source_rename in eq.
 pose proof (h _ el) as elab;cbn [rename_formula] in elab;rewrite ArithmeticRankStampShiftFrame.stamp_rename in elab.
 rewrite rename_term_comp in tr,tag.
 pose proof (mm _ zero) as zz;cbn [rename_formula] in zz;rewrite rename_term_comp in zz.
 assert (Z:derives J (Eq ((ren w s) 0) Zero)) by (eapply transitivity;[exact (h _ ed)|exact zz]).
 assert (T:derives J (constraints k (ren w s))) by (destruct k as [[]|[]|[]];exact (h _ tests)).
 assert (O:derives J (ArithmeticLiftedPassCases.observations (grid (ren w p)) v r)).
 { destruct v as [b|b|b|];cbn [ArithmeticLiftedPassCases.observations] in obs|-*;try exact obs;
   unfold ArithmeticLiftedPassConstructors.first,ArithmeticLiftedPassConstructors.second,ArithmeticLiftedPassConstructors.actual_copy,ArithmeticLiftedPassConstructors.beta_op,
    ArithmeticLiftedPassConstructors.seen,grid,ren in obs|-*;cbn beta iota in obs|-*;rewrite !rename_term_comp in obs;exact obs. }
 pose proof (ArithmeticFusedSymbolicZeroSweepNodes.fixed J (ren w p) k (ren w s) v r (ArithmeticRankedOccurrenceInduction.lift_model G p J w h M) T
 (facts G p k s F J w h)(prior G p k s I J w h) Z (transitivity _ _ _ _ tr (symmetry _ _ _ eq))(transitivity _ _ _ _ tag (symmetry _ _ _ elab)) O) as fixed.
 unfold same;cbn [rename_formula];rewrite !rename_term_comp;apply and_intro;
 [eapply transitivity;[apply symmetry;exact ur|eapply transitivity;[eapply and_left;exact fixed|exact tr]]|
 eapply transitivity;[apply symmetry;exact lab|eapply transitivity;[eapply and_right;exact fixed|exact tag]]].
Qed.
Definition join (p q:nat->term)(i:nat):=match i with 0|1|2|3=>p i|S(S(S(S j)))=>q j end.
Theorem fixed G p q n t l g h N u a (M:derives G (model_at p))(R:derives G (entry p Zero n t l g h))
 (L:derives G (tables q))(E:derives G (ArithmeticLiftedPassConstructors.seen q N t l u a)):derives G (same t l u a).
Proof.
 pose (P:=join p q);eapply (use G P Zero t l N u a);[|apply eq_reflexivity|exact E].
 eapply (ArithmeticRankedOccurrenceInduction.run G motive P Zero n t l g h);[exact M| |exact R].
 intros K f mv;eapply local;[eapply (ArithmeticRankedOccurrenceInduction.lift_model G P K f mv);exact M|].
 pose proof (mv _ L) as lm;unfold tables in lm;rewrite ArithmeticLiftedPassProgram.model_ren in lm;exact lm.
Qed.
End ArithmeticFusedSymbolicZeroSweep.
Print Assumptions ArithmeticFusedSymbolicZeroSweep.fixed.
