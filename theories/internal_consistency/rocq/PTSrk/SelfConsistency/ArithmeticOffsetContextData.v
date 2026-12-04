(** External guards of a direct-offset context relation. Only its base
    carries target Wf; the lift does not assume its desired Wf conclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticDigitSubstitution ArithmeticNaturalTotality ArithmeticContextInsertionBounds ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetLookupSyntax ArithmeticOffsetContextParameters.
Module ArithmeticOffsetContextData.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters.
Definition insertion I r n D k E:=fact I r Context [n;D;k;E].
Definition wf P n E:=ArithmeticNormalizedFacts.fact (out_aux P) (Succ (out_aux_bound P)) Wf [n;E].
Definition code P E:=fact (out_original P) (Succ (out_bound P)) Code [E].
Definition scoped P n D:=fact (src_original P) (Succ (src_bound P)) Context [n;D].
Definition mapped P D E k:=ArithmeticOffsetLookupSyntax.mapped (substitutions P)
 (src_bound P) (src_original P) (out_bound P) (out_original P) D E k (amount P).
Definition offset P k A B:=ArithmeticOffsetSubstitutionSyntax.offset (substitutions P) k (amount P) A B.
Definition seed P:=Add (src_bound P) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)).
Definition enclosed P D E:=ArithmeticPairEnvelope.envelope (ArithmeticContextInsertionBounds.exponent (seed P) D) E.
Lemma enclosed_bounded P D E : bounded (enclosed P D E).
Proof. constructor. Qed.
Lemma enclosed_rename P D E f : rename_formula f (enclosed P D E)=enclosed (rename_parameters f P) (rename_term f D) (rename_term f E).
Proof. unfold enclosed;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticContextInsertionBounds.exponent_rename;reflexivity. Qed.
Lemma enclosed_subst P D E f : subst_formula f (enclosed P D E)=enclosed (subst_parameters f P) (subst_term f D) (subst_term f E).
Proof. unfold enclosed;rewrite ArithmeticNaturalTotality.envelope_subst,ArithmeticContextInsertionBounds.exponent_subst;reflexivity. Qed.
Definition base_point P q n D E:=And (Eq (query n D Zero E) q)
 (And (wf P (Add n (amount P)) E) (And (mapped P D E Zero) (And (code P E) (enclosed P D E)))).
Definition guards P n D k E A B:=And (offset P k A B)
 (And (scoped P (Succ n) (binary GExtend D A))
 (And (code P B) (code P (binary GExtend E B)))).
Definition lift_point P I r q n D k E A B:=And
 (Eq (query (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)) q)
 (And (insertion I r n D k E) (guards P n D k E A B)).
Lemma binary_subst q a b f : subst_term f (binary q a b)=binary q (subst_term f a) (subst_term f b).
Proof. destruct q;reflexivity. Qed.
Lemma insertion_bounded I r n D k E : bounded (insertion I r n D k E).
Proof. apply fact_bounded. Qed.
Lemma wf_bounded P n E : bounded (wf P n E).
Proof. apply ArithmeticNormalizedFacts.fact_bounded. Qed.
Lemma code_bounded P E : bounded (code P E).
Proof. apply fact_bounded. Qed.
Lemma scoped_bounded P n D : bounded (scoped P n D).
Proof. apply fact_bounded. Qed.
Lemma mapped_bounded P D E k : bounded (mapped P D E k).
Proof. apply ArithmeticOffsetLookupSyntax.mapped_bounded. Qed.
Lemma offset_bounded P k A B : bounded (offset P k A B).
Proof. apply fact_bounded. Qed.
Lemma base_point_bounded P q n D E : bounded (base_point P q n D E).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply wf_bounded|apply bounded_and;[apply mapped_bounded|apply bounded_and;[apply code_bounded|apply enclosed_bounded]]]]. Qed.
Lemma guards_bounded P n D k E A B : bounded (guards P n D k E A B).
Proof. apply bounded_and;[apply offset_bounded|apply bounded_and;[apply scoped_bounded|apply bounded_and;apply code_bounded]]. Qed.
Lemma lift_point_bounded P I r q n D k E A B : bounded (lift_point P I r q n D k E A B).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply insertion_bounded|apply guards_bounded]]. Qed.
Lemma insertion_rename I r n D k E f : rename_formula f (insertion I r n D k E)=insertion (rename_term f I) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f k) (rename_term f E).
Proof. unfold insertion;rewrite fact_rename;reflexivity. Qed.
Lemma wf_rename P n E f : rename_formula f (wf P n E)=wf (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. unfold wf;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma code_rename P E f : rename_formula f (code P E)=code (rename_parameters f P) (rename_term f E).
Proof. unfold code;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_rename P n D f : rename_formula f (scoped P n D)=scoped (rename_parameters f P) (rename_term f n) (rename_term f D).
Proof. unfold scoped;rewrite fact_rename;reflexivity. Qed.
Lemma mapped_rename P D E k f : rename_formula f (mapped P D E k)=mapped (rename_parameters f P) (rename_term f D) (rename_term f E) (rename_term f k).
Proof. unfold mapped;rewrite ArithmeticOffsetLookupSyntax.mapped_rename;reflexivity. Qed.
Lemma offset_rename P k A B f : rename_formula f (offset P k A B)=offset (rename_parameters f P) (rename_term f k) (rename_term f A) (rename_term f B).
Proof. unfold offset;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Lemma base_point_rename P q n D E f : rename_formula f (base_point P q n D E)=base_point (rename_parameters f P) (rename_term f q) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold base_point;cbn [rename_formula];rewrite query_rename,wf_rename,mapped_rename,code_rename,enclosed_rename;reflexivity. Qed.
Lemma guards_rename P n D k E A B f : rename_formula f (guards P n D k E A B)=guards (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f k) (rename_term f E) (rename_term f A) (rename_term f B).
Proof. unfold guards;cbn [rename_formula];rewrite offset_rename,scoped_rename,!code_rename,!binary_rename;reflexivity. Qed.
Lemma lift_point_rename P I r q n D k E A B f : rename_formula f (lift_point P I r q n D k E A B)=lift_point (rename_parameters f P) (rename_term f I) (rename_term f r) (rename_term f q) (rename_term f n) (rename_term f D) (rename_term f k) (rename_term f E) (rename_term f A) (rename_term f B).
Proof. unfold lift_point;cbn [rename_formula];rewrite query_rename,insertion_rename,guards_rename,!binary_rename;reflexivity. Qed.
Lemma insertion_subst I r n D k E f : subst_formula f (insertion I r n D k E)=insertion (subst_term f I) (subst_term f r) (subst_term f n) (subst_term f D) (subst_term f k) (subst_term f E).
Proof. unfold insertion;rewrite fact_subst;reflexivity. Qed.
Lemma wf_subst P n E f : subst_formula f (wf P n E)=wf (subst_parameters f P) (subst_term f n) (subst_term f E).
Proof. unfold wf,ArithmeticNormalizedFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma code_subst P E f : subst_formula f (code P E)=code (subst_parameters f P) (subst_term f E).
Proof. unfold code;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_subst P n D f : subst_formula f (scoped P n D)=scoped (subst_parameters f P) (subst_term f n) (subst_term f D).
Proof. unfold scoped;rewrite fact_subst;reflexivity. Qed.
Lemma mapped_subst P D E k f : subst_formula f (mapped P D E k)=mapped (subst_parameters f P) (subst_term f D) (subst_term f E) (subst_term f k).
Proof. unfold mapped;rewrite ArithmeticOffsetLookupSyntax.mapped_subst;reflexivity. Qed.
Lemma offset_subst P k A B f : subst_formula f (offset P k A B)=offset (subst_parameters f P) (subst_term f k) (subst_term f A) (subst_term f B).
Proof. unfold offset;rewrite ArithmeticOffsetSubstitutionSyntax.offset_subst;reflexivity. Qed.
Lemma base_point_subst P q n D E f : subst_formula f (base_point P q n D E)=base_point (subst_parameters f P) (subst_term f q) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold base_point;cbn [subst_formula];rewrite query_subst,wf_subst,mapped_subst,code_subst,enclosed_subst;reflexivity. Qed.
Lemma guards_subst P n D k E A B f : subst_formula f (guards P n D k E A B)=guards (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f k) (subst_term f E) (subst_term f A) (subst_term f B).
Proof. unfold guards;cbn [subst_formula];rewrite offset_subst,scoped_subst,!code_subst,!binary_subst;reflexivity. Qed.
Lemma lift_point_subst P I r q n D k E A B f : subst_formula f (lift_point P I r q n D k E A B)=lift_point (subst_parameters f P) (subst_term f I) (subst_term f r) (subst_term f q) (subst_term f n) (subst_term f D) (subst_term f k) (subst_term f E) (subst_term f A) (subst_term f B).
Proof. unfold lift_point;cbn [subst_formula];rewrite query_subst,insertion_subst,guards_subst,!binary_subst;reflexivity. Qed.
End ArithmeticOffsetContextData.
