(** The source variable and sort clauses at any absolute binder grade.
    The subject and classifier are the named outputs of the compact rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticLocalAssignments
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning
 ArithmeticCallSyntax ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticFusedBinderAssembly
 ArithmeticHereditaryFunctionLeaves ArithmeticTypingOffsetSetup ArithmeticTypingOffsetLeaves ArithmeticFusedGradedLeaves
 ArithmeticFusedResidualVariable ArithmeticFusedPrepaidRows ArithmeticFusedFutureEntry ArithmeticFusedInsertionPaths
 ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticNormalizedProgram ArithmeticModelCarrier.
Module ArithmeticFusedPrepaidRowsLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Local Abbreviation var:=(ArithmeticCheckerProgram.unary TVar).
Local Abbreviation s0:=(sort (ArithmeticCheckerProgram.nc 0)).
Local Abbreviation low P a i:=(ArithmeticCheckerFacts.fact (Q.src_original P) (Succ (Q.src_bound P)) ArithmeticCheckerProgram.Natural [a;i]).
Local Abbreviation rn:=rename_term.

Definition use G p e g t A n D E u B (h:derives G (spec p e g t A))
 (slots:derives G (C.slots (worker p) (out (core p)) (world p e) (seed p) g n D E))
 (subj:derives G (run (worker p) Zero n E t u)) (class:derives G (run (worker p) Zero n E A B))
 (typed:derives G (ty (out (core p)) n D u B)):
 derives G (V.validity (world p e) (seed p) g (node Zero n D u B)).
Proof.
 pose (a:=fun i=>match i with 0=>B|1=>u|2=>E|3=>D|_=>n end).
 assert (fit:forall i,i<5->derives G (Le (a i) (limit p))).
 { intros [|[|[|[|[|i]]]]] hi;cbn [a];try lia;unfold limit,C.box.
   all: eapply transitive;[apply ArithmeticDiscreteOrder.reflects|].
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 3 typed).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 2 typed).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;n;E;t;u] 2 subj).
   - apply ArithmeticAdditionCancellation.extend_right.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 1 typed).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 0 typed).
   - apply ArithmeticDigitBounds.extend_left. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ a fit h) as take.
 rewrite point_sub,map_comp,!ArithmeticLocalAssignments.assign_up in take.
 assert (same:map (fun x=>subst_term (ArithmeticLocalAssignments.assign 5 a) (up 5 x)) p=p).
 { rewrite <-(map_id p) at 2;apply map_ext,ArithmeticLocalAssignments.assign_up. }
 change (derives G (point (map (fun x=>subst_term (ArithmeticLocalAssignments.assign 5 a) (up 5 x)) p) e g t A n D E u B)) in take.
 rewrite same in take.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ take slots) subj) class) typed).
Defined.

Definition variable G p e g a A (m:derives G (K.conditions (worker p))):derives G (spec p e g (var a) A).
Proof.
 pose proof (push 5 (limit p) G _ m) as mm;unfold raise in mm;rewrite K.conditions_rename in mm.
 unfold spec;apply introduce;unfold point,up;rewrite ArithmeticArgumentPruning.unary_rename.
 do 4 apply imp_intro;eapply C.variable;[do 4 apply under;exact mm|do 3 apply under;apply here|do 2 apply under;apply here|apply here].
Defined.

Definition sort_at G p e g a i n D E u B (m:derives G (K.conditions (worker p)))
 (target:derives G (ArithmeticTypingOffsetSetup.conditions (core p))) (numeral:derives G (low (core p) a i))
 (subj:derives G (run (worker p) Zero n E (sort a) u)) (class:derives G (run (worker p) Zero n E s0 B))
 (typed:derives G (ty (out (core p)) n D u B)):
 derives G (V.validity (world p e) (seed p) g (node Zero n D u B)).
Proof.
 pose proof (ArithmeticFusedBinderAssembly.functional _ _ m) as f.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value _ _ _ _ _ _ _ f subj) as su.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value _ _ _ _ _ _ _ f class) as sb.
 eapply (ArithmeticFusedResidualVariable.move_root _ _ _ _ n D (sort a) s0);[apply eq_reflexivity|exact su|exact sb|].
 apply V.restrict;eapply ArithmeticFusedGradedLeaves.sort_valid;[exact target|exact numeral|].
 eapply ArithmeticTypingOffsetLeaves.values_transport;[exact su|exact sb|exact typed].
Defined.
Definition sort_spec G p e g a i (m:derives G (K.conditions (worker p)))
 (target:derives G (ArithmeticTypingOffsetSetup.conditions (core p))) (number:derives G (low (core p) a i)):
 derives G (spec p e g (sort a) s0).
Proof.
 pose proof (push 5 (limit p) G _ m) as mm;unfold raise in mm;rewrite K.conditions_rename in mm.
 pose proof (push 5 (limit p) G _ target) as tt;unfold raise in tt;rewrite ArithmeticTypingOffsetSetup.conditions_rename in tt.
 pose proof (push 5 (limit p) G _ number) as zz;unfold raise in zz;rewrite ArithmeticCheckerFacts.fact_rename in zz.
 unfold spec;apply introduce;unfold point,up;rewrite !ArithmeticArgumentPruning.unary_rename.
 do 4 apply imp_intro;eapply (sort_at _ (map (rn (fun x=>5+x)) p) (up 5 e) (up 5 g) (up 5 a) (up 5 i));
 [do 4 apply under;exact mm|do 4 apply under;exact tt|do 4 apply under;exact zz|
  do 2 apply under;apply here|apply under,here|apply here].
Defined.
End ArithmeticFusedPrepaidRowsLeaves.
Print Assumptions ArithmeticFusedPrepaidRowsLeaves.use.
Print Assumptions ArithmeticFusedPrepaidRowsLeaves.variable.
Print Assumptions ArithmeticFusedPrepaidRowsLeaves.sort_spec.
