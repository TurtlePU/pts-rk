(** Original beta contraction at arbitrary tokens. The redex observation
    supplies the entire argument bank, the exact domain and the body witness. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.
From PTSrk.FiniteObservations Require Import ObservationProgram VariableCut ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources ForwardBank CutInduction.
From ObserverSubstitution Require RebuildLambda PullLookup PullResources.
From ObserverExpansion Require Traversal.
From ObserverContraction Require Import Join Graft.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).

Lemma from_body G P a E xs u b y q d ds (M:derives G (ready P)) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (B:derives G (old P Tree [a;cell E xs;b;q;d])) (D:derives G (old P Children [a;E;u;xs;ds])):
 derives G (found (new_bound P) (new_table P) a E y q).
Proof.
 pose (md:=and_left _ _ _ M).
 assert (alg:derives G (aligned P Zero a (cell E xs) E u)).
 { apply and_intro;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|apply and_intro].
   - apply PullLookup.base,PullResources.from_models,md.
   - eapply ForwardBank.initial;[exact md|exact D]. }
 pose (grafted:=Graft.substitute G P true _ _ _ _ _ _ _ _ _ M B C alg).
 eapply use_rebuilt;[exact grafted|];intros J f e mv fit row;rewrite found_rename.
 eapply ArgumentSelection.offer;exact row.
Qed.

Lemma from_head G P a E A b u y xs q df ds (M:derives G (ready P)) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (head:derives G (old P Tree [a;E;lam A b;pair_term xs q;df]))
 (args:derives G (old P Children [a;E;u;xs;ds])):derives G (found (new_bound P) (new_table P) a E y q).
Proof. pose (md:=and_left _ _ _ M).
 pose (B:=VariableCut.lambda_body _ _ _ _ _ _ _ _ _ _ _ _ ltac:(component md) head).
 eapply (RebuildLambda.use_found _ P);[exact B|];intros J f d mv body;rewrite found_rename,ArithmeticBinaryConstructors.binary_rename in *.
 clear B md;carry mv M;carry mv C;carry mv args;eapply (from_body J (map_terms (rn f) P));[exact M|exact C|exact body|exact args].
Qed.
Theorem contract G P a E A b u y q d (M:derives G (ready P)) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (redex:derives G (old P Tree [a;E;app (lam A b) u;q;d])):derives G (found (new_bound P) (new_table P) a E y q).
Proof.
 pose (md:=and_left _ _ _ M).
 pose (children:=Traversal.invert G false _ _ _ _ _ _ _ _ _ _ ltac:(component md) redex).
 unfold Traversal.children in children;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact children].
 unfold ArithmeticQuantifierBlocks.raise;rewrite found_rename.
 match goal with |-derives (?mat::?ctx) _=>pose (mv:=enter G 3 (old_bound P) mat);pose (data:=here ctx mat) end.
 pose (kids:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose (both:=and_right _ _ _ kids). pose proof (and_left _ _ _ both) as fn.
 unfold ArithmeticClauseFormula.up in fn;rewrite ArithmeticBinaryConstructors.binary_rename in fn.
 clear children md;carry mv M;carry mv C;eapply (from_head _ (map_terms (rn (fun i=>3+i)) P));[exact M|exact C|exact fn|exact (and_right _ _ _ both)].
Qed.
Print Assumptions contract.
