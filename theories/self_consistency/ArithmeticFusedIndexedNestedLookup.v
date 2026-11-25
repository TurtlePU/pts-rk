(** Reading any two corresponding slots commutes with the target single substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentLookupViews ArithmeticEnvironmentScopeCases ArithmeticShiftCancellation
 ArithmeticSubstitutionVariableValues ArithmeticFusedIndexedNestedLookupSyntax ArithmeticFusedIndexedNestedSetup ArithmeticFusedIndexedNestedView.
Module ArithmeticFusedIndexedNestedLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module S:=ArithmeticFusedIndexedNestedLookupSyntax.ArithmeticFusedIndexedNestedLookupSyntax.
Module V:=ArithmeticFusedIndexedNestedView.ArithmeticFusedIndexedNestedView.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition replace_env G Q E E' i x (eq:derives G (Eq E' E)) (h:derives G (S.get Q E i x)):
 derives G (S.get Q E' i x).
Proof. eapply ArithmeticFactTransport.transport;[|exact h];split;[apply symmetry;exact eq|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]. Defined.
Definition rejected G Q E i x B (m:derives G (A.conditions Q)) (eq:derives G (Eq (atom GEmpty) E)) (get:derives G (S.get Q E i x)):derives G B.
Proof. apply false_elim;eapply ArithmeticEnvironmentScopeCases.empty_get;[exact (M.worker_model _ _ (and_left _ _ _ m))|exact (replace_env _ _ _ _ _ _ eq get)]. Defined.
Definition at_var G Q E E0 a x (m:derives G (A.conditions Q)) (eq:derives G (Eq (ext E0 a) E)) (row:derives G (S.get Q E Zero x)):
 derives G (Eq x a).
Proof. eapply ArithmeticEnvironmentLookupViews.zero_value;[exact (M.worker_model _ _ (and_left _ _ _ m))|exact (replace_env _ _ _ _ _ _ eq row)]. Defined.
Definition tail G Q E E0 a i x (m:derives G (A.conditions Q)) (eq:derives G (Eq (ext E0 a) E)) (row:derives G (S.get Q E (Succ i) x)):
 derives G (S.get Q E0 i x).
Proof. eapply ArithmeticEnvironmentLookupViews.successor_view;[exact (M.worker_model _ _ (and_left _ _ _ m))|exact (replace_env _ _ _ _ _ _ eq row)]. Defined.
Definition input G Q d w h h' y (eq:derives G (Eq h h')) (s:derives G (S.single Q d w h y)):derives G (S.single Q d w h' y).
Proof. eapply ArithmeticFactTransport.transport;[|exact s];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|split;[apply eq_reflexivity|exact tt]]]]. Defined.
Local Ltac moved mv m data mm ff:=pose proof (mv _ m) as mm;rewrite A.cond_ren in mm;
 pose proof (mv _ data) as ff;rewrite S.fields_ren in ff.
Definition zero_point G Q d w E F x h y (m:derives G (A.conditions Q)) (data:derives G (S.fields Q Zero d w E F x h y)):derives G (Eq y x).
Proof.
 eapply (V.view G Q d w E F _ (and_left _ _ _ (and_right _ _ _ m)) (and_left _ _ _ data)).
 - intros H f mv le ri;moved mv m data mm ff; eapply rejected;[exact mm|exact le|field ff].
 - intros H f mv E0 F0 a b le ri old regular;moved mv m data mm ff;cbn [rename_formula].
   pose (ex:=at_var _ _ _ _ _ _ mm le (and_left _ _ _ (and_right _ _ _ ff))).
   pose (eh:=at_var _ _ _ _ _ _ mm ri (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ff)))).
   eapply transitivity;[|apply symmetry;exact ex].
   eapply ArithmeticShiftCancellation.cancel;[exact (M.completion_model _ _ (and_left _ _ _ mm))|exact regular|eapply input;[exact eh|field ff]].
 - intros H f mv E0 F0 a le ri old num;moved mv m data mm ff;cbn [rename_formula].
   pose (ex:=at_var _ _ _ _ _ _ mm le (and_left _ _ _ (and_right _ _ _ ff))).
   pose (eh:=at_var _ _ _ _ _ _ mm ri (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ff)))).
   eapply transitivity;[|apply symmetry;exact ex].
   eapply ArithmeticSubstitutionVariableValues.selected_value;[exact (M.completion_model _ _ (and_left _ _ _ mm))|exact num|eapply input;[exact eh|field ff]].
Defined.
Definition succ_point G Q i d w E F x h y (m:derives G (A.conditions Q)) (ih:derives G (S.at_code Q i))
 (data:derives G (S.fields Q (Succ i) d w E F x h y)):derives G (Eq y x).
Proof.
 eapply (V.view G Q d w E F _ (and_left _ _ _ (and_right _ _ _ m)) (and_left _ _ _ data)).
 - intros H f mv le ri;moved mv m data mm ff;eapply rejected;[exact mm|exact le|field ff].
 - intros H f mv E0 F0 a b le ri old shift0;moved mv m data mm ff.
   pose proof (mv _ ih) as use;rewrite S.at_rename in use. eapply S.use_at;[exact use|apply and_intro;[exact old|apply and_intro;[|apply and_intro;[|field ff]]]].
   + eapply tail;[exact mm|exact le|field ff].
   + eapply tail;[exact mm|exact ri|field ff].
 - intros H f mv E0 F0 a le ri old num;moved mv m data mm ff.
   pose proof (mv _ ih) as use;rewrite S.at_rename in use. eapply S.use_at;[exact use|apply and_intro;[exact old|apply and_intro;[|apply and_intro;[|field ff]]]].
   + eapply tail;[exact mm|exact le|field ff].
   + eapply tail;[exact mm|exact ri|field ff].
Defined.
Definition all G Q (m:derives G (A.conditions Q)):derives G (All (S.property Q)).
Proof.
 apply induct;[apply S.at_bounded|rewrite S.property_inst|].
 - pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (A.box Q) G _ m) as mm;unfold raise in mm;rewrite A.cond_ren in mm.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply zero_point;[apply under;exact mm|apply here].
 - pose proof (renaming _ _ Datatypes.S m) as mm;rewrite A.cond_ren in mm.
   apply all_intro,imp_intro;rewrite S.property_next.
   match goal with |-derives (?p::?K) _=>pose proof (under K p _ mm) as model;pose proof (here K p) as ih end.
   pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (A.box (A.rename_parameters Datatypes.S Q)) _ _ model) as m0;unfold raise in m0;rewrite A.cond_ren in m0.
   change (derives (S.property Q::List.map shift_formula G) (S.at_code (A.rename_parameters Datatypes.S Q) (Var 0))) in ih.
   pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (A.box (A.rename_parameters Datatypes.S Q)) _ _ ih) as prev;unfold raise in prev;rewrite S.at_rename in prev.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply succ_point;[apply under;exact m0|apply under;exact prev|apply here].
Defined.
Definition read G Q i d w E F x h y (m:derives G (A.conditions Q)) (g:derives G (S.fields Q i d w E F x h y)):derives G (Eq y x).
Proof. pose proof (all_elim G _ i (all G Q m)) as h0;rewrite S.property_inst in h0;exact (S.use_at _ _ _ _ _ _ _ _ _ _ h0 g). Defined.
End ArithmeticFusedIndexedNestedLookup.
Print Assumptions ArithmeticFusedIndexedNestedLookup.read.
