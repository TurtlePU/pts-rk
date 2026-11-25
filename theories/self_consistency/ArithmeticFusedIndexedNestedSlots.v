(** The two zero-rank environment lookups in a captured contraction. At
    the newly bound slot the argument is selected. Every older value is
    shifted once and the real target substitution cancels that shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentMapSeed ArithmeticMappedLookupAgreement
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNumericConstructors ArithmeticSubstitutionVariableValues ArithmeticShiftCancellation
 ArithmeticEnvironmentLookupViews ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations
 ArithmeticRawReplacementProgram ArithmeticRawReplacementRenamingBase ArithmeticNormalHistoryTraversal.
Module ArithmeticFusedIndexedNestedSlots.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module S:=ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Module T:=ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Module O:=ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Module N:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Local Abbreviation get P E i v:=(T.old P ArithmeticHereditaryProgram.EnvGet [E;i;v]).
Local Abbreviation sh P d v w:=(T.target P Shift [d;v;w]).
Local Abbreviation sub P d w h y:=(T.target P Substitute [d;w;h;y]).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Definition mapped G P E F i x h (m:derives G (S.conditions P))
 (map:derives G (T.raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (l:derives G (get P E i x)) (r:derives G (get P F i h)):derives G (sh P Zero x h).
Proof.
 pose (n:=S.naturality P). pose (nm:=S.naturality_conditions G P m).
 eapply (ArithmeticMappedLookupAgreement.lookup_naturality G (N.base n) (N.lookup_bound n) (N.lookup_table n) Zero E F i x h);
 [exact (N.map_conditions _ _ nm)|exact (N.lookup_model _ _ nm)|exact (N.lookup_capacity _ _ nm)| |exact l|exact r].
 eapply ArithmeticEnvironmentMapSeed.from_shift;[exact (N.map_conditions _ _ nm)|exact (O.map_fact G P E F m map)].
Defined.
Definition at_zero G P E F u x h y (m:derives G (S.conditions P))
 (l:derives G (get P (ext E u) Zero x)) (r:derives G (get P (T.lifted F) Zero h))
 (s:derives G (sub P Zero u h y)):derives G (Eq y x).
Proof.
 pose (wk:=O.worker_model G P m). pose (mc:=O.completion_model G P m).
 pose (left:=ArithmeticEnvironmentLookupViews.zero_value _ _ _ _ _ _ _ _ _ wk l).
 pose (right:=ArithmeticEnvironmentLookupViews.zero_value _ _ _ _ _ _ _ _ _ wk r).
 eapply transitivity;[|apply symmetry;exact left].
 eapply (ArithmeticSubstitutionVariableValues.selected_value G _ _ Zero u Zero y);[exact mc| |].
 - eapply ArithmeticNumericConstructors.zero;[exact mc|exact (N.zero_guard G _ (S.naturality_conditions G P m))].
 - eapply ArithmeticFactTransport.transport;[|exact s].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact right|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition successor G P E F u i x h y (m:derives G (S.conditions P))
 (map:derives G (T.raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (l:derives G (get P (ext E u) (Succ i) x)) (r:derives G (get P (T.lifted F) (Succ i) h))
 (s:derives G (sub P Zero u h y)):derives G (Eq y x).
Proof.
 eapply (ArithmeticShiftCancellation.cancel G _ _ Zero u x h y);[exact (O.completion_model G P m)| |exact s].
 pose (wk:=O.worker_model G P m). eapply mapped;[exact m|exact map| |].
 - eapply ArithmeticEnvironmentLookupViews.successor_view;[exact wk|exact l].
 - eapply ArithmeticEnvironmentLookupViews.successor_view;[exact wk|exact r].
Defined.
Definition inputs P E F u i x h y:=And (T.raw P ArithmeticRawReplacementProgram.Map [E;F])
 (And (get P (ext E u) i x) (And (get P (T.lifted F) i h) (sub P Zero u h y))).
Lemma inputs_ren P E F u i x h y f:rename_formula f (inputs P E F u i x h y)=inputs (S.rename_parameters f P)
 (rename_term f E) (rename_term f F) (rename_term f u) (rename_term f i) (rename_term f x) (rename_term f h) (rename_term f y).
Proof. unfold inputs;cbn [rename_formula];rewrite T.raw_rename,!T.old_rename,T.target_rename;
 cbn [List.map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,T.lifted_rename;reflexivity. Qed.
Definition index G P E i j h (e:derives G (Eq i j)) (at_i:derives G (get P E i h)):
 derives G (get P E j h).
Proof. eapply ArithmeticFactTransport.transport;[|exact at_i].
 split;[apply eq_reflexivity|split;[exact e|split;[apply eq_reflexivity|exact tt]]]. Defined.
Definition agreement G P E F u i x h y (m:derives G (S.conditions P)) (in0:derives G (inputs P E F u i x h y)):derives G (Eq y x).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G i)| |].
 - pose (fields:=and_right _ _ _ in0).
   eapply at_zero;[apply under;exact m|eapply index;[apply here|apply under;eapply and_left;exact fields]|
    eapply index;[apply here|apply under;eapply and_left;eapply and_right;exact fields]|apply under;do 2 eapply and_right;exact fields].
 - pose proof (renaming _ _ Datatypes.S in0) as ii;rewrite inputs_ren in ii.
   pose proof (renaming _ _ Datatypes.S m) as mm;rewrite S.conditions_rename in mm.
   eapply ex_elim;[apply here|];unfold shift_formula;cbn [rename_formula].
   pose (fields:=and_right _ _ _ ii).
   eapply successor;[do 2 apply under;exact mm|do 2 apply under;eapply and_left;exact ii|
    eapply index;[eapply and_right;apply here|do 2 apply under;eapply and_left;exact fields]|
    eapply index;[eapply and_right;apply here|do 2 apply under;eapply and_left;eapply and_right;exact fields]|
    do 2 apply under;do 2 eapply and_right;exact fields].
Defined.
Definition variable G P n E F u a i x h y (m:derives G (S.conditions P))
 (map:derives G (T.raw P ArithmeticRawReplacementProgram.Map [E;F])) (num:derives G (T.target P Natural [a;i]))
 (l:derives G (T.raw P ArithmeticRawReplacementProgram.Replace [n;ext E u;var a;x]))
 (r:derives G (T.raw P ArithmeticRawReplacementProgram.Replace [Succ n;T.lifted F;var a;h]))
 (s:derives G (sub P Zero u h y)):derives G (Eq y x).
Proof. eapply agreement;[exact m|apply and_intro;[exact map|apply and_intro;[|apply and_intro;[|exact s]]]].
 - eapply O.variable_lookup;[exact m|exact num|exact l].
 - eapply O.variable_lookup;[exact m|exact num|exact r]. Defined.
End ArithmeticFusedIndexedNestedSlots.
Print Assumptions ArithmeticFusedIndexedNestedSlots.agreement.
Print Assumptions ArithmeticFusedIndexedNestedSlots.variable.
