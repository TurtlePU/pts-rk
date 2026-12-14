(** Single substitution at an arbitrary cutoff agrees with the independently
    evaluated simultaneous replacement on a related environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticRawInterchangeOperations ArithmeticRawInterchangeLeaves ArithmeticFusedIndexedNestedShape ArithmeticFusedIndexedNestedLookup
 ArithmeticFusedIndexedCompositionSyntax ArithmeticFusedIndexedCompositionNodes.
Module ArithmeticFusedIndexedComposition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Module C:=ArithmeticFusedIndexedCompositionSyntax.ArithmeticFusedIndexedCompositionSyntax.
Module S0:=C.S0. Module T:=C.T. Module R:=C.R.
Module O:=ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition source G P tab t s n d w E F x h y (eq:derives G (Eq t s)) (f:derives G (C.fields P tab t n d w E F x h y)):
 derives G (C.fields P tab s n d w E F x h y).
Proof.
 apply and_intro;[field f|apply and_intro;[field f|apply and_intro;[|apply and_intro;[|field f]]]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ f)))];
   repeat first[split|exact eq|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ f))))];
   repeat first[split|exact eq|apply eq_reflexivity|exact tt].
Defined.
Definition step G P tab t n d w E F x h y (m:derives G (C.models P tab)) (ih:derives G (ArithmeticInductionSyntax.before (C.property P tab) t))
 (f:derives G (C.fields P tab t n d w E F x h y)):derives G (Eq y x).
Proof.
 eapply (ArithmeticFusedIndexedNestedShape.view G P n E t x);[field m|field f| | |].
 - intros H r mv a shape;pose proof (mv _ f) as ff;rewrite C.fields_ren in ff;pose proof (mv _ m) as mm;rewrite C.models_ren in mm.
   pose proof (source _ _ _ _ _ _ _ _ _ _ _ _ _ shape ff) as gg.
   eapply (ArithmeticRawInterchangeLeaves.sort H (S0.rename_parameters r P) (rn r n) (rn r E) (rn r F) (rn r d) (rn r w) a);
   [field mm|field gg|field gg|field gg].
 - intros H r mv a i shape num;pose proof (mv _ f) as ff;rewrite C.fields_ren in ff;pose proof (mv _ m) as mm;rewrite C.models_ren in mm.
   pose proof (source _ _ _ _ _ _ _ _ _ _ _ _ _ shape ff) as gg.
   eapply (ArithmeticFusedIndexedNestedLookup.read H (C.checker (S0.rename_parameters r P) (rn r tab)) i (rn r d) (rn r w) (rn r E) (rn r F) (rn r x) (rn r h));
   [field mm|apply and_intro;[field gg|apply and_intro;[|apply and_intro;[|field gg]]]].
   + eapply O.variable_lookup;[field mm|exact num|field gg].
   + eapply O.variable_lookup;[field mm|exact num|field gg].
 - intros H r mv q a b shape;pose proof (mv _ f) as ff;rewrite C.fields_ren in ff;pose proof (mv _ m) as mm;rewrite C.models_ren in mm.
   pose proof (mv _ ih) as prev;rewrite ArithmeticInductionSyntax.before_rename,C.property_ren in prev.
   eapply (ArithmeticFusedIndexedCompositionNodes.node H q (S0.rename_parameters r P) (rn r tab) (rn r n) (rn r d)
      (rn r w) (rn r E) (rn r F) a b (rn r x) (rn r h) (rn r y)).
   apply and_intro;[exact mm|apply and_intro;[|apply and_intro;[|exact (source _ _ _ _ _ _ _ _ _ _ _ _ _ shape ff)]]].
   + eapply C.prior;[exact prev|eapply right_equality;[apply symmetry;exact shape|apply first_bound]].
   + eapply C.prior;[exact prev|eapply right_equality;[apply symmetry;exact shape|apply second_bound]].
Defined.
Definition at_step G P tab t (m:derives G (C.models P tab)) (ih:derives G (ArithmeticInductionSyntax.before (C.property P tab) t)):
 derives G (C.at_code P tab t).
Proof.
 pose proof (push 8 (C.box P) G _ m) as mm;unfold raise in mm;rewrite C.models_ren in mm.
 pose proof (push 8 (C.box P) G _ ih) as hi;unfold raise in hi;rewrite ArithmeticInductionSyntax.before_rename,C.property_ren in hi.
 apply introduce,imp_intro;eapply step;[apply under;exact mm|apply under;exact hi|apply here].
Defined.
Definition all G P tab (m:derives G (C.models P tab)):derives G (All (C.property P tab)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply C.at_bounded|].
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite C.models_ren in mm.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact mm|].
 match goal with |-derives ?H _=>refine (eq_rect _ (fun A=>derives H A) _ _ (C.past_property P tab)) end;apply here.
Defined.
Definition agreement G P tab t n d w E F x h y (m:derives G (C.models P tab)) (f:derives G (C.fields P tab t n d w E F x h y)):
 derives G (Eq y x).
Proof. pose proof (all_elim G _ t (all G P tab m)) as obs;rewrite C.property_inst in obs;exact (C.use_at _ _ _ _ _ _ _ _ _ _ _ _ obs f). Defined.
End ArithmeticFusedIndexedComposition.
Print Assumptions ArithmeticFusedIndexedComposition.agreement.
