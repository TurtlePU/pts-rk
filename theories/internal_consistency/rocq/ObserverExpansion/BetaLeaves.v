(** Original substitution leaf clauses, including the selected operand at arbitrary depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticNumeralDeductions ArithmeticTreeDeductions
 ArithmeticRelativeHornCases ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases VariableCut.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftNodes.
From ObserverExpansion Require Import BankBinder BetaInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Local Abbreviation cv:=(atom CVar).
Local Abbreviation var:=(unary TVar).
Ltac move_row mv h:=let z:=fresh in pose proof (mv _ h) as z;unfold formed,old,new,rawf in z;
 rewrite ?ready_ren,?models_ren,?aligned_ren,?prior_ren,?rebuilt_ren,?fact_rename in z;
 cbn [rename_formula rename_term map] in z;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in z;exact z.
Ltac move_goal:=unfold ArithmeticQuantifierBlocks.raise;rewrite rebuilt_ren;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename.
Lemma witness_floor G P a E y q d (M:derives G (models P)) (O:derives G (old P Tree [a;E;y;q;d])):
 derives G (Le cv (square d)).
Proof.
 assert (five:derives G (Le (numeral 5) d)).
 { eapply ObservationProgram.inversion;[component M|exact O|]. cbn [heads branches];repeat split;unfold branch,ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
   all:eapply right_equality;[read_field 4|].
   all:first [apply (ArithmeticNumeralDeductions.order 20 5);lia|apply (ArithmeticNumeralDeductions.order 21 5);lia|
      eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 5);lia|apply ArithmeticPairDeductions.tag_bound]]. }
 eapply transitive;[|exact (ArithmeticPairSquaring.monotone _ _ _ five)].
 eapply right_equality;[apply symmetry;apply (ArithmeticNumeralDeductions.multiply 5 5)|apply (ArithmeticNumeralDeductions.order 25 21);lia].
Qed.
Lemma variable G P k a E F u c y q d i (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;y;q;d])) (C:derives G (rawf P Substitute [k;u;var c;y]))
 (N:derives G (rawf P Natural [c;i])) (L:derives G (guarded P F i q)):derives G (rebuilt P true a F (var c) q d).
Proof.
 pose (m:=and_left _ _ _ M). pose (bound:=witness_floor _ _ _ _ _ _ _ m O).
 eapply save;[exact bound|]. eapply write_variable;[component m|exact N| |exact (price_row _ _ true _ _ _ _ _ _ _ _ _ _ M O C A bound)].
 eapply imp_elim;[exact L|]. apply price;[exact m|cbn;lia|].
 repeat split;first [exact tt|exact (destination _ _ _ _ (old_field _ _ _ _ 1 O) (and_left _ _ _ A))|
 apply field;eapply transitive;[first [exact (raw_field _ _ _ _ 1 N)|exact (old_field _ _ _ _ 3 O)]|component m]].
Qed.
Lemma selected_case G P k a E F u c q d (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;u;q;d])) (C:derives G (rawf P Substitute [k;u;var c;u]))
 (N:derives G (rawf P Natural [c;k])) (Q:derives G (formed P true q)):derives G (rebuilt P true a F (var c) q d).
Proof. eapply variable;[exact M|exact A|exact O|exact C|exact N|
 exact (use_selected _ _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ A)) O Q)]. Qed.
Definition index (above:bool) i:=if above then Succ i else i.
Definition guard (above:bool) k i:=if above then Le k i else Le (Succ i) k.
Lemma free_case G P above k a E F u c h q d i (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;var h;q;d])) (C:derives G (rawf P Substitute [k;u;var c;var h]))
 (N:derives G (rawf P Natural [c;index above i])) (D:derives G (rawf P Natural [h;i]))
 (cmp:derives G (guard above k i)):derives G (rebuilt P true a F (var c) q d).
Proof. pose (m:=and_left _ _ _ M).
 pose (l:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) ltac:(component m) D O).
 pose (both:=ShiftLookup.read _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ A)) l).
 eapply variable;[exact M|exact A|exact O|exact C|exact N|destruct above;
 first [exact (imp_elim _ _ _ (and_right _ _ _ both) cmp)|exact (imp_elim _ _ _ (and_left _ _ _ both) cmp)]].
Qed.
Lemma sort_case G P k a E F u c q d (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;unary TSort c;q;d])) (C:derives G (rawf P Substitute [k;u;unary TSort c;unary TSort c])):
 derives G (rebuilt P true a F (unary TSort c) q d).
Proof. pose (m:=and_left _ _ _ M). pose (label:=ObservationProgram.sort_inversion _ _ _ _ _ _ _ _ _ _ ltac:(component m) O).
 assert (tok:derives G (Eq (atom NZero) q)).
 { eapply ObservationProgram.inversion;[component m|exact O|]. cbn [heads branches];repeat split;unfold branch,ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
   all:first [read_field 3|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate]. }
 pose (bound:=transitive _ _ _ _ (ArithmeticNumeralDeductions.order 21 20 ltac:(lia) G) (witness_floor _ _ _ _ _ _ _ m O)).
 pose (pay:=price_row _ _ true _ _ _ _ _ _ _ _ _ _ M O C A bound).
 assert (eq:ArithmeticFactTransport.fields G [a;F;unary TSort a;atom NZero;atom CSort] [a;F;unary TSort c;q;atom CSort]).
 { repeat split;first [apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact label]|exact tok|exact tt]. }
 eapply save;[exact bound|eapply ArithmeticFactTransport.transport;[exact eq|]].
 eapply ObservationProgram.sort_observed;[component m|eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ _ _ _ eq)|exact pay]].
Qed.
Print Assumptions selected_case.
