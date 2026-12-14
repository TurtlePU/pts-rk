(** Original substitution leaf clauses, including the selected operand at arbitrary depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticNumeralDeductions ArithmeticTreeDeductions
 ArithmeticRelativeHornCases ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases VariableCut.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftNodes.
From ObserverSubstitution Require Import PullLookup ForwardBank CutInduction.
From ObserverForwardCost Require Import CostLinks Bank Induction JoinMeasured Fields.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.

Local Abbreviation cv:=(atom CVar).
Local Abbreviation var:=(unary TVar).
Ltac move_row mv h:=let z:=fresh in pose proof (mv _ h) as z;unfold old,new,rawf in z;
 rewrite ?ready_ren,?models_ren,?aligned_ren,?prior_ren,?rebuilt_ren,?fact_rename in z;
 cbn [rename_formula rename_term map] in z;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in z;exact z.
Ltac move_goal:=unfold ArithmeticQuantifierBlocks.raise;rewrite rebuilt_ren;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename.
Lemma literal G P tag rel fields (m:derives G (models P)) (o:derives G (old P rel fields)):
 derives G (Le (atom tag) (pool P)).
Proof. eapply transitive;[|eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ o)|component m]].
 eapply transitive with (t:=numeral 32);[apply ArithmeticNumeralDeductions.order;pose proof (tag_bound tag);lia|apply ArithmeticPairDeductions.tag_bound].
Qed.
Lemma leaf_witness G P tag code label a E q d (M:derives G (models P))
 (kind:((tag=TSort)*(label=CSort)+(tag=TVar)*(label=CVar))%type)
 (O:derives G (old P Tree [a;E;unary tag code;q;d])):derives G (Eq (atom label) d).
Proof. destruct kind as [[-> ->]|[-> ->]];eapply ObservationProgram.inversion;[component M|exact O| |component M|exact O|];
 cbn [heads branches];repeat split;unfold branch,ArithmeticQuantifierBlocks.raise;cbn [rename_formula];
 first [read_field 4|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate]. Qed.
Lemma change_source G c t q d z e (H:derives G (Eq d z)) (A:derives G (link c t q d e)):
 derives G (link c t q z e).
Proof. destruct c as [u v l];pose proof (eq_subst G d z (link (Prices (shift_term u) (shift_term v) (shift_term l)) t (shift_term q) (Var 0) (shift_term e))) as x;
 unfold inst in x;rewrite !link_sub in x;unfold act in x;cbn [carrier table factor subst_term replace_zero] in x;rewrite !instantiate_shift_term in x;exact (x H A). Qed.
Lemma selected_case G P k a E F u c q d (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;var c;q;d])) (C:derives G (rawf P Substitute [k;u;var c;u]))
 (N:derives G (rawf P Natural [c;k])):derives G (rebuilt P true a F u q d).
Proof. pose (m:=and_left _ _ _ M).
 pose (l:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) ltac:(component m) N O).
 pose (s:=Bank.read _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ A)) l).
 eapply rebuilt_d;[apply (leaf_witness _ _ TVar _ CVar _ _ _ _ m (inr (eq_refl,eq_refl)) O)|].
 eapply use_supply;[exact s|];intros J f w mv small pay obs;rewrite rebuilt_ren.
 eapply save;[apply seed;exact small|exact pay|exact obs]. Qed.
Definition index (above:bool) i:=if above then Succ i else i.
Definition guard (above:bool) k i:=if above then Le k i else Le (Succ i) k.
Lemma free_case G P above k a E F u c h q d i (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;var c;q;d])) (C:derives G (rawf P Substitute [k;u;var c;var h]))
 (N:derives G (rawf P Natural [c;index above i])) (D:derives G (rawf P Natural [h;i]))
 (cmp:derives G (guard above k i)):derives G (rebuilt P true a F (var h) q d).
Proof. pose (m:=and_left _ _ _ M).
 pose (l:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) ltac:(component m) N O).
 pose (payment:=reserve _ _ true _ _ _ _ _ _ _ _ _ M O C A).
 pose (small:=seed _ _ d _ (literal _ _ CVar _ _ m O)).
 eapply save;[exact small|eapply change_source;[exact (leaf_witness _ _ TVar _ CVar _ _ _ _ m (inr (eq_refl,eq_refl)) O)|apply CostLinks.identity;exact (and_right _ _ _ (and_right _ _ _ (financing _ _ M)))]|eapply write_variable;[component m|exact D| |exact (spend _ _ true _ _ _ _ _ _ m payment small)]].
 assert (ib:derives G (Le i (old_bound P))) by
 (destruct above;[apply ArithmeticCallBounds.forget_successor;exact (old_field _ _ _ _ 1 l)|exact (old_field _ _ _ _ 1 l)]).
 pose (p:=PullLookup.read _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ A)) ib (old_field _ _ _ _ 3 O)).
assert (guarded0:derives G (guarded P F i q)) by (destruct above;
 first [exact (imp_elim _ _ _ (imp_elim _ _ _ (and_right _ _ _ p) cmp) l)|exact (imp_elim _ _ _ (imp_elim _ _ _ (and_left _ _ _ p) cmp) l)]).
 eapply imp_elim;[exact guarded0|]. apply price;[exact m|cbn;lia|]. repeat split;first [exact tt|apply field;component payment|
 apply field;eapply transitive;[exact (raw_field _ _ _ _ 1 D)|component m]].
Qed.
Lemma sort_case G P k a E F u c q d (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;unary TSort c;q;d])) (C:derives G (rawf P Substitute [k;u;unary TSort c;unary TSort c])):
 derives G (rebuilt P true a F (unary TSort c) q d).
Proof. pose (m:=and_left _ _ _ M). pose (label:=ObservationProgram.sort_inversion _ _ _ _ _ _ _ _ _ _ ltac:(component m) O).
 assert (tok:derives G (Eq (atom NZero) q)).
 { eapply ObservationProgram.inversion;[component m|exact O|]. cbn [heads branches];repeat split;unfold branch,ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
   all:first [read_field 3|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate]. }
 pose (bound:=seed _ _ d _ (literal _ _ CSort _ _ m O)).
 pose (pay:=spend _ _ true _ _ _ _ _ _ m (reserve _ _ true _ _ _ _ _ _ _ _ _ M O C A) bound).
 assert (eq:ArithmeticFactTransport.fields G [a;F;unary TSort a;atom NZero;atom CSort] [a;F;unary TSort c;q;atom CSort]).
 { repeat split;first [apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact label]|exact tok|exact tt]. }
 eapply save;[exact bound|eapply change_source;[exact (leaf_witness _ _ TSort _ CSort _ _ _ _ m (inl (eq_refl,eq_refl)) O)|apply CostLinks.identity;exact (and_right _ _ _ (and_right _ _ _ (financing _ _ M)))]|eapply ArithmeticFactTransport.transport;[exact eq|]].
 eapply ObservationProgram.sort_observed;[component m|eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ _ _ _ eq)|exact pay]].
Qed.
Print Assumptions selected_case.
