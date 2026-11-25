(** A returned function applied to another function needs a substitution
    at the argument's exact classifier grade. The domain and body grades
    of both lambdas and the actual reset environment are constructed in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedProductGrades ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedZeroHead
 ArithmeticFusedBetaReset ArithmeticClauseFormula.
Module ArithmeticFusedFunctionalArgument.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation Q:=ArithmeticTypedSingleSetup.source.
Local Abbreviation ren:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation upH:=ArithmeticTypedSingleSetup.up_parameters.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grd J a i:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) ArithmeticCheckerProgram.Natural [a;i]).
Local Abbreviation fields:=ArithmeticWorkerBodyParallelResetGrade.fields.
Local Abbreviation exposed:=ArithmeticWorkerBodyParallelResetGrade.exposed.
Local Abbreviation reset:=ArithmeticFusedBetaReset.result.
Local Abbreviation rn:=rename_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].

Definition positive G J n D A t X i (E:derives G (exposed J n D A t X i)):
 derives G (Le (Succ Zero) i).
Proof.
 eapply (eliminate 5 (normal_bound J));[|exact E];match goal with |-derives (?F::?C) _=>pose proof (here C F) as h end.
 assert (lo:derives _ (ArithmeticTypedProductGrades.bounds (Var 2)(Var 0)(up 5 i))) by (get h).
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|eapply and_left;exact lo].
Qed.
Definition point H n D A t X Z U v r C a i b j:=And (fields (Q H) n D A t (pi X Z) r C a i b j)
 (And (Le (Succ Zero) i) (And (exposed (Q H) n D U v X i) (reset H i n D X (lam U v)))).
Definition next H n D A t X Z U v r:=exists_block 5 (normal_bound (Q H))
 (point (upH 5 H) (up 5 n)(up 5 D)(up 5 A)(up 5 t)(up 5 X)(up 5 Z)(up 5 U)(up 5 v)(up 5 r)
 (Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma point_ren H n D A t X Z U v r C a i b j f:rename_formula f (point H n D A t X Z U v r C a i b j)=
 point (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f X)(rn f Z)(rn f U)(rn f v)(rn f r)(rn f C)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelResetGrade.fields_rename,
 ArithmeticWorkerBodyParallelResetGrade.exposed_rename,ArithmeticFusedBetaReset.result_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma next_ren H n D A t X Z U v r f:rename_formula f (next H n D A t X Z U v r)=
 next (ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f X)(rn f Z)(rn f U)(rn f v)(rn f r).
Proof. unfold next;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold upH,ren;rewrite !ArithmeticTypedSingleSetup.map_parameters_compose;f_equal. f_equal;apply ArithmeticTypedSingleSetup.map_parameters_ext.
 intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Definition at_fields G H n D A t X Z U v r C a i b j (M:derives G (md H))
 (NO:derives G (nf (Q H) n (lam A t))) (TY:derives G (typing (Q H) n D (lam U v) X)) (NU:derives G (nf (Q H) n (lam U v)))
 (F:derives G (fields (Q H) n D A t (pi X Z) r C a i b j)):derives G (point H n D A t X Z U v r C a i b j).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ M)) as mq.
 assert (prod:derives G (Eq (pi X Z) (pi A C))) by (get F).
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ prod) as eq.
 assert (st:derives G (typing (Q H) n D X (sort a))).
 { eapply ArithmeticFactTransport.transport;[|exact (ltac:(get F):derives G (typing (Q H) n D A (sort a)))];try apply symmetry in eq;eqs. }
 assert (nx:derives G (nf (Q H) n X)).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.LamNode n A t mq NO))];try apply symmetry in eq;eqs. }
 assert (num:derives G (grd (Q H) a i)) by (get F).
 pose proof (ArithmeticWorkerBodyParallelResetGrade.graded _ _ _ _ _ _ _ _ mq NU TY
 (ArithmeticTypedEnvironment.class_intro _ _ i _ _ _ _ _ num (reflexive G i) st)) as inner.
 apply and_intro;[exact F|apply and_intro;[exact (positive _ _ _ _ _ _ _ _ inner)|apply and_intro;[exact inner|]]].
 eapply (ArithmeticFusedBetaReset.construct G H i n D X (lam U v) a i);
 [exact M|exact st|exact nx|exact TY|exact NU|exact num|apply reflexive|exact (ArithmeticFusedBetaReset.formation_bound _ _ _ _ _ _ _ M st num)].
Qed.
Theorem functional G H n D A t X Z U v r (M:derives G (md H)) (NO:derives G (nf (Q H) n (lam A t)))
 (TY:derives G (typing (Q H) n D (lam U v) X)) (NU:derives G (nf (Q H) n (lam U v)))
 (F:derives G (exposed (Q H) n D A t (pi X Z) r)):derives G (next H n D A t X Z U v r).
Proof.
 pose proof (push 5 (normal_bound (Q H)) G _ M) as mm;unfold raise in mm;rewrite ArithmeticTypedSingleSetup.conditions_rename in mm.
 pose proof (push 5 (normal_bound (Q H)) G _ NO) as no;unfold raise in no;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in no.
 pose proof (push 5 (normal_bound (Q H)) G _ TY) as ty;unfold raise in ty;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in ty.
 pose proof (push 5 (normal_bound (Q H)) G _ NU) as nu;unfold raise in nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nu.
 unfold next;eapply (ArithmeticBoundedBlockMapping.map_block 5 (normal_bound (Q H)));[|exact F].
 eapply at_fields;[apply under;exact mm|apply under;exact no|apply under;exact ty|apply under;exact nu|].
 unfold up;rewrite ArithmeticBinaryConstructors.binary_rename;apply here.
Qed.
End ArithmeticFusedFunctionalArgument.
Print Assumptions ArithmeticFusedFunctionalArgument.functional.
