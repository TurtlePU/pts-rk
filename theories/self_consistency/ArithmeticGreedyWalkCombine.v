(** Map the literal rows of an original-step history under one constructor
    and prepend them to an already constructed suffix in a second checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCallBounds ArithmeticGreedyWalkSyntax ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionRules.
Module ArithmeticGreedyWalkCombine.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticGreedyWalkSyntax.ArithmeticGreedyWalkSyntax.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation step:=ArithmeticOriginalStepProgram.fact.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition morphism G k (p:nat->term):=forall K f,mv G K f->forall x y,
 derives K (step (rename_term f (p 0)) (rename_term f(p 1)) (rename_term f(p 2)) x y)->
 derives K (step (rename_term f (p 7)) (rename_term f(p 8)) (rename_term f(p 9)) (lift k (rename_term f(p 10)) x) (lift k (rename_term f(p 10)) y)).
Definition under_map G K f (m:mv G K f) k p (H:morphism G k p):morphism K k (ren f p).
Proof. intros I g h x y E;unfold ren in E|-*;rewrite !rename_term_comp in E|-*;rewrite (rename_term_comp (p 10) g f);exact (H I (fun i=>g (f i)) (ArithmeticSuperdevelopmentSubstitutionRules.compose _ _ _ _ _ m h) x y E). Defined.
Definition enlarge G B R n t u i j (D:derives G (Le i j)) (H:derives G (walk B R n t u i)):derives G (walk B R n t u j).
Proof. unfold walk in H;eapply (eliminate 2 _);[|exact H];unfold raise;rewrite ArithmeticNormalHistorySyntax.result_rename;eapply (ArithmeticNormalHistoryConstructors.introduce _ _ _ _ _ _ _ (Var 1) (Var 0));[eapply transitive;[eapply and_left;apply here|apply under;exact (push 2 (ArithmeticNormalHistorySyntax.storage B) G _ D)]|eapply and_right;apply here]. Defined.
Definition config (p:nat->term):=ArithmeticParallelHistoryInvariantSyntax.Config (p 0) (p 1) (p 2) (p 6) (p 5) (p 4) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Record valid G k (p:nat->term):Type:=Valid {map:morphism G k p; original:derives G (trace p);
 tail:derives G (walk (p 7) (p 8) (p 9) (lift k (p 10) (p 4)) (p 11) (p 12));
 room:derives G (Le (Add (p 12) (p 5)) (p 7))}.
Arguments map {G k p} _. Arguments original {G k p} _. Arguments tail {G k p} _. Arguments room {G k p} _.
Definition moved G k p K f (m:mv G K f) (F:valid G k p):valid K k (ren f p).
Proof. destruct F as [M T W C];constructor;[exact (under_map _ _ _ m k p M)|pose proof (m _ T) as h;rewrite trace_rename in h;exact h|pose proof (m _ W) as h;rewrite ArithmeticNormalHistorySyntax.result_rename,lift_rename in h;exact h|exact (m _ C)]. Defined.
Definition zero G k p (F:valid G k p):derives G (level k p Zero).
Proof.
 apply build;intros K f m z I D;pose (q:=ren f p);pose proof (moved _ _ _ _ _ m F) as ff.
 pose proof (ArithmeticNormalHistoryTraversal.digit_unique K (q 6) (Succ(q 0)) Zero z (q 4) D (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (original ff))) as eq.
 eapply (enlarge K _ _ _ _ _ (q 12));[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticNormalHistoryConstructors.equal_start;[apply lift_equal;apply symmetry;exact eq|exact (tail ff)].
Defined.
Definition next G k p i (F:valid G k p) (P:derives G (level k p i)):derives G (level k p (Succ i)).
Proof.
 apply build;intros K f m z I D;pose (q:=ren f p);pose (a:=rename_term f i);pose proof (moved _ _ _ _ _ m F) as ff.
 eapply (ArithmeticParallelHistoryInvariant.open_previous K (config q) a z);[exact I|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (original ff))|exact D|].
 intros C g h v V E;rewrite suffix_rename;pose (r:=ren g q).
 pose proof (h _ (m _ P)) as pp;rewrite !level_rename in pp.
 pose proof (use C k r (rename_term g a) v pp (ArithmeticCallBounds.forget_successor _ _ _ (h _ I)) V) as prev.
 eapply (ArithmeticNormalHistoryConstructors.prepend C (r 7) (r 8) (r 9) (lift k (r 10) (rename_term g z)) (lift k (r 10) v) (r 11) _ (Add (r 12) (rename_term g a))).
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact (h _ I)|exact (h _ (room ff))].
 - apply arithmetic,addition_successor.
 - exact (map ff C g h (rename_term g z) v E).
 - exact prev.
Defined.
Theorem traced G k p (F:valid G k p):derives G (suffix k p (p 3) (p 5)).
Proof.
 assert (H:derives G (All (property k p))).
 {apply induct;[apply level_bounded|rewrite inst_property;exact (zero G k p F)|rewrite next_property;apply all_intro,imp_intro].
 match goal with |-derives ?C _=>assert (m:mv G C S) by (intros A h;apply under,renaming;exact h) end.
 exact (next _ k (ren S p) (Var 0) (moved _ _ _ _ _ m F) (here _ _)). }
 pose proof (all_elim _ _ (p 5) H) as I;rewrite inst_property in I;exact (use G k p (p 5) (p 3) I (reflexive _ _) (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (original F))).
Qed.
Definition values (B R n t u l L C Q m s v j:term) i:=match i with 0=>B|1=>R|2=>n|3=>t|4=>u|5=>l|6=>L|7=>C|8=>Q|9=>m|10=>s|11=>v|_=>j end.
Definition combine G k B R n t u l C Q m s v j (H:derives G (walk B R n t u l)) (T:derives G (walk C Q m (lift k s u) v j)) (N:derives G (Le (Add j l) C))
 (F:morphism G k (values B R n t u l Zero C Q m s v j)):derives G (walk C Q m (lift k s t) v (Add j l)).
Proof.
 unfold walk in H;eapply (eliminate 2 _);[|exact H];unfold raise;rewrite ArithmeticNormalHistorySyntax.result_rename,lift_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticNormalHistorySyntax.storage B) G A) as g end.
 pose (z:=fun i=>2+i);pose (p:=values (up 2 B) (up 2 R) (up 2 n) (up 2 t) (up 2 u) (Var 1) (Var 0) (up 2 C) (up 2 Q) (up 2 m) (up 2 s) (up 2 v) (up 2 j)).
 assert (b:derives _ (Le (Add (up 2 j) (Var 1)) (Add (up 2 j) (up 2 l)))) by (apply ArithmeticAdditionOrder.right_monotone;eapply and_left;apply here).
 eapply enlarge;[exact b|];eapply (traced _ k p);constructor.
 - exact (under_map _ _ _ g k _ F).
 - eapply and_right;apply here.
 - pose proof (g _ T) as h;rewrite ArithmeticNormalHistorySyntax.result_rename,lift_rename in h;exact h.
 - eapply transitive;[exact b|exact (g _ N)].
Defined.
End ArithmeticGreedyWalkCombine.
Print Assumptions ArithmeticGreedyWalkCombine.combine.
