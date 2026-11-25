(** A bounded witness records the actual weakened classifier, the
    weakening of the original operand, and the sorted lookup map in the
    same target context. Bounds come from the returned typing row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticTypingOffsetOrigin ArithmeticOffsetShiftProgram ArithmeticTypedOffsetPrefix
 ArithmeticSortedLookupMap ArithmeticFusedSymbolicOffsetRoot ArithmeticProjectedBinderBudget ArithmeticFusedSymbolicTargetWindow ArithmeticSourceModelWitnesses
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticDiscreteOrder ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicOffsetEvidence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation val:=ArithmeticProjectedBinderOffsets.value. Local Abbreviation map0:=ArithmeticFusedSymbolicOffsetRoot.map0.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation sub:=subst_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition point Q F (r:nat->term)n k C D u V:= And (val F (r 0)(r 1)(r 2)(r 3) k D u V)(And (map0 Q F C D k V)(typed (dst F)n D u V)).
Lemma mapped_sub B R W T C E d V f:subst_formula f (ArithmeticSortedLookupMap.mapped B R W T C E d V)=
 ArithmeticSortedLookupMap.mapped (sub f B)(sub f R)(sub f W)(sub f T)(sub f C)(sub f E)(sub f d)(sub f V).
Proof. unfold ArithmeticSortedLookupMap.mapped;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticSortedLookupMap.point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma point_sub Q F r n k C D u V f:subst_formula f(point Q F r n k C D u V)=point (subst_parameters f Q)(O.subst_parameters f F)(fun i=>sub f(r i))(sub f n)(sub f k)(sub f C)(sub f D)(sub f u)(sub f V).
Proof. unfold point,val,map0,typed;cbn [subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,!ArithmeticTypingOffsetOrigin.offset_subst,mapped_sub,
 ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst;reflexivity. Qed.
Lemma point_ren Q F r n k C D u V f:rename_formula f(point Q F r n k C D u V)=point (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f V).
Proof. unfold point,map0;cbn [rename_formula];rewrite ArithmeticProjectedBinderOffsets.value_ren,ArithmeticSortedLookupMap.mapped_ren,ArithmeticProjectedBinderWeakening.typed_ren;reflexivity. Qed.
Lemma point_ext Q F r s n k C D u V (e:forall i,i<4->r i=s i):point Q F r n k C D u V=point Q F s n k C D u V.
Proof. unfold point;rewrite (e 0),(e 1),(e 2),(e 3) by lia;reflexivity. Qed.
Definition evidence Q F (r:nat->term)n k C D u:=ArithmeticBoundedQuantifierBlocks.exists_block 1 (O.out_aux_bound F)
 (point (up_parameters 1 Q)(O.up_parameters 1 F)(fun i=>up 1(r i))(up 1 n)(up 1 k)(up 1 C)(up 1 D)(up 1 u)(Var 0)).
Lemma ev_ren Q F r n k C D u f:rename_formula f(evidence Q F r n k C D u)=evidence (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold evidence;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,up_parameters_rename,O.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;
 apply f_equal,point_ext;intros i _;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma ev_sub Q F r n k C D u f:subst_formula f(evidence Q F r n k C D u)=evidence (subst_parameters f Q)(O.subst_parameters f F)(fun i=>sub f(r i))(sub f n)(sub f k)(sub f C)(sub f D)(sub f u).
Proof. unfold evidence;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,up_parameters_subst,O.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;
 apply f_equal,point_ext;intros i _;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma bounded_ev Q F r n k C D u:bounded(evidence Q F r n k C D u).
Proof. unfold evidence;apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold point,val,typed,map0;
 repeat first [apply ArithmeticTypedOffsetPrefix.state_bounded|apply ArithmeticOffsetShiftProgram.fact_bounded|apply ArithmeticSortedLookupMap.mapped_bounded|
 apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded|apply bounded_and]. Qed.
Definition pack G Q F r n k C D u V (h:derives G (point Q F r n k C D u V)):derives G (evidence Q F r n k C D u).
Proof. unfold evidence;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>V)).
 - intros i _;apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;u;V]3
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h)))).
 - rewrite point_sub,parameters_assign,O.parameters_assign,!ArithmeticLocalAssignments.assign_up.
   eapply eq_rect;[exact h|apply point_ext;intros i _;symmetry;apply ArithmeticLocalAssignments.assign_up].
Qed.
Definition open0 G Q F r n k C D u X (h:derives G (evidence Q F r n k C D u))
 (go:forall J f V,mv G J f->derives J (point (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)V)->derives J (rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact h];unfold ArithmeticQuantifierBlocks.raise.
 eapply (go _ (fun i=>1+i)(Var 0)(ArithmeticSourceModelWitnesses.under_block 1 G (O.out_aux_bound F)_));apply here. Defined.
End ArithmeticFusedSymbolicOffsetEvidence.
Print Assumptions ArithmeticFusedSymbolicOffsetEvidence.pack.
