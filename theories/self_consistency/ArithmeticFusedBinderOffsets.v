(** Invert the actual lambda/classifier offsets at an edge. Both outputs
    use the same shifted annotation and both body offsets use Succ k. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticOffsetShiftNodeView ArithmeticOffsetScopedFunctionality
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftCoherenceSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticFusedPathAnnotation
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments.
Module ArithmeticFusedBinderOffsets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions.ArithmeticFormulaActions.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module S:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module V:=ArithmeticOffsetShiftNodeView.ArithmeticOffsetShiftNodeView.
Module K:=ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation node tag a t:=(binary tag a t).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation la:=StructuralCodes.TLam.
Local Abbreviation pi:=StructuralCodes.TPi.
Local Abbreviation point_view q P:= (V.point q (Q.offset_table P) (Succ (Q.offset_bound P))).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let J:=constr:(and_right _ _ _ H) in field J].

Definition point P k d b t B u U a v A:=And (Eq u (node la a v)) (And (Eq U (node pi a A))
 (And (off P k d b a) (And (off P (Succ k) d t v) (off P (Succ k) d B A)))).
Definition result P k d b t B u U:=exists_block 3 (Q.offset_bound P)
 (point (Q.up_parameters 3 P) (up 3 k) (up 3 d) (up 3 b) (up 3 t) (up 3 B) (up 3 u) (up 3 U)
   (Var 2) (Var 1) (Var 0)).
Lemma point_ren P k d b t B u U a v A f:rename_formula f (point P k d b t B u U a v A)=
 point (Q.rename_parameters f P) (rn f k) (rn f d) (rn f b) (rn f t) (rn f B) (rn f u) (rn f U) (rn f a) (rn f v) (rn f A).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !ArithmeticTypingOffsetOrigin.offset_rename,!K.binary_rename;reflexivity. Qed.
Lemma point_sub P k d b t B u U a v A f:subst_formula f (point P k d b t B u U a v A)=
 point (Q.subst_parameters f P) (sb f k) (sb f d) (sb f b) (sb f t) (sb f B) (sb f u) (sb f U) (sb f a) (sb f v) (sb f A).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !ArithmeticTypingOffsetOrigin.offset_subst;
 unfold binary,unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma result_ren P k d b t B u U f:rename_formula f (result P k d b t B u U)=
 result (Q.rename_parameters f P) (rn f k) (rn f d) (rn f b) (rn f t) (rn f B) (rn f u) (rn f U).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,Q.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.

Definition pack G P k d b t B u U a v A (p:derives G (point P k d b t B u U a v A)):
 derives G (result P k d b t B u U).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun j=>match j with 0=>A|1=>v|_=>a end)).
 - intros [|[|[|j]]] hj;try lia;
   first [exact (ArithmeticOffsetSubstitutionSyntax.field G (Q.substitutions P) (Succ k) d B A 3 ltac:(field p))
   |exact (ArithmeticOffsetSubstitutionSyntax.field G (Q.substitutions P) (Succ k) d t v 3 ltac:(field p))
   |exact (ArithmeticOffsetSubstitutionSyntax.field G (Q.substitutions P) k d b a 3 ltac:(field p))].
 - rewrite point_sub,Q.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact p.
Defined.

Definition align G P n k d b t B u U a v a' A
 (m:derives G (ArithmeticTypingOffsetSetup.conditions P)) (cutoff:derives G (Le k n))
 (amount:derives G (Le d (Q.amount P))) (nf:derives G (ArithmeticFusedPathAnnotation.normal P n b))
 (lam:derives G (point_view K.LamNode P k d b t u a v))
 (prod:derives G (point_view K.PiNode P k d b B U a' A)) :
 derives G (point P k d b t B u U a v A).
Proof.
 assert (eq:derives G (Eq a' a)).
 { eapply (ArithmeticOffsetScopedFunctionality.unique G (Q.substitutions P) n k d b);
   [apply ArithmeticTypingOffsetModels.substitution_conditions;exact m
   |eapply transitive;[exact amount|apply ArithmeticTypingOffsetModels.amount_input_bound;exact m]
   |exact cutoff|exact (ArithmeticFusedPathAnnotation.scope G P n b m nf)|field prod|field lam]. }
 apply and_intro;[field lam|apply and_intro].
 - eapply ArithmeticEquality.transitivity;[field prod|apply K.binary_equal;[exact eq|apply eq_reflexivity]].
 - apply and_intro;[field lam|apply and_intro;[field lam|field prod]].
Defined.

Definition view G q P k d b t u (m:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (shift:derives G (off P k d (binary (K.tag q) b t) u)) :
 derives G (V.result q (Q.offset_bound P) (Q.offset_table P) k d b t u).
Proof.
 eapply V.node_view;[|exact shift].
 exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticTypingOffsetModels.coherence_conditions G P m)).
Defined.

Definition after_subject G P n k d b t B u U a v
 (m:derives G (ArithmeticTypingOffsetSetup.conditions P)) (cutoff:derives G (Le k n))
 (amount:derives G (Le d (Q.amount P))) (nf:derives G (ArithmeticFusedPathAnnotation.normal P n b))
 (lam:derives G (point_view K.LamNode P k d b t u a v))
 (prod:derives G (off P k d (node pi b B) U)) : derives G (result P k d b t B u U).
Proof.
 pose (q:=fun i=>2+i);pose (W:=Q.offset_bound P).
 pose proof (push 2 W G _ m) as pm;unfold raise in pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
 pose proof (push 2 W G _ nf) as pn;unfold raise,ArithmeticFusedPathAnnotation.normal in pn;
 rewrite ArithmeticCheckerFacts.fact_rename in pn.
 pose proof (push 2 W G _ lam) as pl;unfold raise in pl;rewrite V.point_rename in pl.
 pose proof (push 2 W G _ cutoff) as pk.
 pose proof (push 2 W G _ amount) as pd.
 eapply (eliminate 2 W);[|exact (view G K.PiNode P k d b B U m prod)].
 unfold raise;rewrite result_ren.
 apply (pack _ (Q.up_parameters 2 P) (up 2 k) (up 2 d) (up 2 b) (up 2 t) (up 2 B) (up 2 u) (up 2 U) (up 2 a) (up 2 v) (Var 0)).
 eapply (align _ (Q.up_parameters 2 P) (up 2 n) (up 2 k) (up 2 d) (up 2 b) (up 2 t) (up 2 B) (up 2 u) (up 2 U)
    (up 2 a) (up 2 v) (Var 1) (Var 0));
 [apply under;exact pm|apply under;exact pk|apply under;exact pd|apply under;exact pn|apply under;exact pl|apply here].
Defined.

Definition extract G P n k d b t B u U
 (m:derives G (ArithmeticTypingOffsetSetup.conditions P)) (cutoff:derives G (Le k n))
 (amount:derives G (Le d (Q.amount P))) (nf:derives G (ArithmeticFusedPathAnnotation.normal P n b))
 (lam:derives G (off P k d (node la b t) u)) (prod:derives G (off P k d (node pi b B) U)) :
 derives G (result P k d b t B u U).
Proof.
 pose (W:=Q.offset_bound P).
 pose proof (push 2 W G _ m) as pm;unfold raise in pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
 pose proof (push 2 W G _ nf) as pn;unfold raise,ArithmeticFusedPathAnnotation.normal in pn;
 rewrite ArithmeticCheckerFacts.fact_rename in pn.
 pose proof (push 2 W G _ prod) as pp;unfold raise in pp;rewrite ArithmeticTypingOffsetOrigin.offset_rename,K.binary_rename in pp.
 pose proof (push 2 W G _ cutoff) as pk.
 pose proof (push 2 W G _ amount) as pd.
 eapply (eliminate 2 W);[|exact (view G K.LamNode P k d b t u m lam)].
 unfold raise;rewrite result_ren.
 eapply (after_subject _ (Q.up_parameters 2 P) (up 2 n) (up 2 k) (up 2 d) (up 2 b) (up 2 t) (up 2 B) (up 2 u) (up 2 U) (Var 1) (Var 0));
 [apply under;exact pm|apply under;exact pk|apply under;exact pd|apply under;exact pn|apply here|apply under;exact pp].
Defined.
End ArithmeticFusedBinderOffsets.
Print Assumptions ArithmeticFusedBinderOffsets.extract.
