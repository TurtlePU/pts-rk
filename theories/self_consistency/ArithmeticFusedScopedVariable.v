(** A variable and its dependent classifier survive any finite sequence
    of recovered intermediate contexts, then any terminal insertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallArguments ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetContextInvariant ArithmeticOffsetLookupSyntax ArithmeticIndexOffset
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureInsertionBinder
 ArithmeticNormalizedProgram ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion
 ArithmeticSourceModelWitnesses ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetOperations
 ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedLookupRecovery ArithmeticFusedPhysicalVariable.
Module ArithmeticFusedScopedVariable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Local Abbreviation witness:=ArithmeticFusedPhysicalVariable.witness.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation valid P:=(ArithmeticTypingOffsetSetup.conditions (W.core P)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition value P n D t A:=exists_block 2 (Q.offset_bound (W.core P))
 (witness (Q.up_parameters 2 (W.core P)) (up 2 n) (up 2 D) (up 2 t) (up 2 A) (Var 1) (Var 0)).
Lemma witness_sub P n D t A a i f:subst_formula f (witness P n D t A a i)=
 witness (Q.subst_parameters f P) (sb f n) (sb f D) (sb f t) (sb f A) (sb f a) (sb f i).
Proof. unfold witness;cbn [subst_formula];unfold unary,atom;rewrite ArithmeticCallSyntax.pair_subst,ArithmeticCallSyntax.numeral_subst,!ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma value_ren P n D t A f:rename_formula f (value P n D t A)=value (W.ren f P) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold value;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticFusedPhysicalVariable.witness_ren,
 Q.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma value_sub P n D t A f:subst_formula f (value P n D t A)=value (W.sub f P) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold value;rewrite ArithmeticGroundHornSyntax.block_subst,witness_sub,Q.up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma value_bounded P n D t A:bounded (value P n D t A).
Proof. apply exists_bounded;unfold witness;repeat first [apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition pack G P n D t A a i (h:derives G (witness (W.core P) n D t A a i)):derives G (value P n D t A).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>i|_=>a end)).
 - intros [|j] hj;apply ArithmeticDiscreteOrder.reflects;
   first [exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [a;i] 1 ltac:(field h))
         |exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [a;i] 0 ltac:(field h))].
 - rewrite witness_sub,Q.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Defined.
Definition transport G P n D t A n' D' t' A' (en:derives G (Eq n n')) (ed:derives G (Eq D D'))
 (et:derives G (Eq t t')) (ea:derives G (Eq A A')) (h:derives G (value P n D t A)):
 derives G (value P n' D' t' A').
Proof.
 pose (b:=Q.offset_bound (W.core P)).
 pose proof (push 2 b G _ en) as pn. pose proof (push 2 b G _ ed) as pd.
 pose proof (push 2 b G _ et) as pt. pose proof (push 2 b G _ ea) as pa.
 eapply (eliminate 2 b);[|exact h]. unfold raise;rewrite value_ren.
 eapply (pack _ (W.up0 2 P) _ _ _ _ (Var 1) (Var 0)).
 match goal with |-derives (?w::?J) _=>pose proof (here J w) as wh end.
 apply and_intro;[eapply transitivity;[apply symmetry,under;exact pt|field wh]|apply and_intro;[field wh|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact wh].
   split;[apply under;exact pd|split;[apply eq_reflexivity|split;[apply under;exact pa|exact tt]]].
 - eapply right_equality;[apply under;exact pn|field wh].
Defined.
Definition after_at G P n D t A a i d I k Y y B (m:derives G (valid P))
 (h:derives G (witness (W.core P) n D t A a i))
 (ask:derives G (ArithmeticFusedScopedPaths.possible P n D t A d I k Y y B)):
 derives G (value P (Add n d) Y y B).
Proof.
 eapply (ArithmeticFusedPhysicalVariable.image _ (W.core P) k d t a i y);[exact m|field h|field h|field (and_left _ _ _ ask)|].
 intros J f b j mv eq numj ij. rewrite value_ren.
 pose proof (mv _ ask) as rq;rewrite ArithmeticFusedScopedPaths.possible_ren in rq.
 pose proof (mv _ h) as wh;rewrite ArithmeticFusedPhysicalVariable.witness_ren in wh.
 pose proof (mv _ m) as mo;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mo.
 pose (q:=ArithmeticTypingOffsetReamount.at_amount (W.core (W.ren f P)) (rn f d) (rn f I)).
 pose proof (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ rq))) as w.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ mo w) as mq.
 pose proof (ArithmeticOffsetContextInvariant.valid J (Q.contexts q) (rn f I) (rn f n) (rn f D) (rn f k) (rn f Y)
   (ArithmeticTypingOffsetSetup.insertion_model _ q mq) (ArithmeticTypingOffsetSetup.context_conditions _ q mq) ltac:(field w)) as env.
 eapply (pack _ (W.ren f P) _ _ _ _ b j);apply and_intro;[exact eq|apply and_intro;[exact numj|apply and_intro]].
 - eapply (ArithmeticFusedLookupRecovery.map_point _ (W.core (W.ren f P)) (rn f D) (rn f Y) (rn f k) (rn f d));
   [field rq|field env|exact (ArithmeticTypingOffsetModels.amount_input_bound _ q mq)|field wh|exact ij|field (and_left _ _ _ rq)].
 - eapply ArithmeticFusedPhysicalVariable.index_bound;[field wh|exact ij].
Defined.
Definition after G P n D t A d I k Y y B (m:derives G (valid P)) (h:derives G (value P n D t A))
 (ask:derives G (ArithmeticFusedScopedPaths.possible P n D t A d I k Y y B)):
 derives G (value P (Add n d) Y y B).
Proof.
 pose (b:=Q.offset_bound (W.core P)).
 pose proof (push 2 b G _ m) as mm;unfold raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (push 2 b G _ ask) as aa;unfold raise in aa;rewrite ArithmeticFusedScopedPaths.possible_ren in aa.
 eapply (eliminate 2 b);[|exact h]. unfold raise;rewrite value_ren.
 eapply (after_at _ (W.up0 2 P) (up 2 n) (up 2 D) (up 2 t) (up 2 A) (Var 1) (Var 0)
 (up 2 d) (up 2 I) (up 2 k));[apply under;exact mm|apply here|apply under;exact aa].
Defined.
Definition terminal G P n D t A (m:derives G (valid P)) (h:derives G (value P n D t A)):
 derives G (W.all P n D t A).
Proof.
 pose proof (push 2 (Q.offset_bound (W.core P)) G _ m) as mm;unfold raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 eapply (eliminate 2 (Q.offset_bound (W.core P)));[|exact h]. unfold raise;rewrite W.all_ren.
 eapply (ArithmeticFusedPhysicalVariable.terminal _ (W.up0 2 P) _ _ _ _ (Var 1) (Var 0));[apply under;exact mm|apply here].
Defined.
Definition from_original G P n D a A (m:derives G (valid P))
 (source:derives G (ArithmeticTypingOffsetOrigin.origin (W.core P) n D (unary StructuralCodes.TVar a) A)):
 derives G (value P n D (unary StructuralCodes.TVar a) A).
Proof.
  pose (B:=Q.src_bound (W.core P)). pose (R:=Q.src_original (W.core P)). pose (T:=Q.src_aux (W.core P)).
  eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G StructuralCodes.TVar B R (Succ B) T (Succ B)
    n D a A (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m) source)].
  split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite value_ren.
  pose (q:=Q.up_parameters 5 (W.core P)). pose (f:=fun j=>5+j).
  match goal with |-derives (?h::?J) _=>
    pose (mv:=ArithmeticSourceModelWitnesses.under_block 5 G B h);
    let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in let xs:=constr:([n;D;unary StructuralCodes.TVar a;A]) in
    let arg:=constr:(ArithmeticRelativeHornArguments.argument (h::J) rule R (Succ B) T (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
      [Var 0;Var 1;unary StructuralCodes.TVar (Var 2);Var 4] xs) in
    pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as ed;
    pose proof (arg 2 eq_refl (here _ _)) as et;pose proof (arg 3 eq_refl (here _ _)) as ea;
    let row:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs) in
    pose proof (and_left _ _ _ (ArithmeticRelativeHornArguments.tests (h::J) rule R (Succ B) T (Succ B) row (here _ _))) as scope;
    pose proof (ArithmeticRelativeHornArguments.external_premise (h::J) rule R (Succ B) T (Succ B) row 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as index;
    pose proof (ArithmeticRelativeHornArguments.external_premise (h::J) rule R (Succ B) T (Succ B) row 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as lookup0 end.
  pose proof (mv _ m) as mq;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mq.
  eapply (pack _ (W.up0 5 P) (up 5 n) (up 5 D) (up 5 (unary StructuralCodes.TVar a)) (up 5 A) (Var 2) (Var 3)).
  apply and_intro;[apply symmetry;exact et|apply and_intro;[exact (ArithmeticTypingOffsetOperations.old_offset_fact _ q Natural [Var 2;Var 3] mq index)|]].
  apply and_intro;[|eapply right_equality;[exact en|exact scope]].
  eapply (ArithmeticTypingOffsetModels.old_scope_fact _ q Lookup [up 5 D;Var 3;up 5 A] mq).
  eapply ArithmeticFactTransport.transport;[|exact lookup0];split;[exact ed|split;[apply eq_reflexivity|split;[exact ea|exact tt]]].
Defined.
End ArithmeticFusedScopedVariable.
Print Assumptions ArithmeticFusedScopedVariable.after.
Print Assumptions ArithmeticFusedScopedVariable.terminal.
Print Assumptions ArithmeticFusedScopedVariable.from_original.
