(** Two original lookup tables witness how each entry changes under one
    insertion of arbitrary amount at an arbitrary de Bruijn cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticArgumentPruning
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup.

Module ArithmeticFusedCapturedReindexEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Local Abbreviation ext:= (binary GExtend).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation get T w E i x:= (fact T (Succ w) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;x]).
Definition offset P c d x y:=ArithmeticOffsetShiftProgram.fact (offset_table P) (Succ (offset_bound P)) c d x y.
Definition row P c d E F i x y:=Imp (get (source_table P) (source_bound P) E i x)
 (Imp (get (target_table P) (target_bound P) F i y) (offset P c d x y)).
Definition box P:=Add (source_bound P) (target_bound P).
Definition mapped P c d E F:=alls 3 (box P) (row (up_parameters 3 P) (up 3 c) (up 3 d)
 (up 3 E) (up 3 F) (Var 2) (Var 1) (Var 0)).
Lemma offset_ren P c d x y f:rename_formula f (offset P c d x y)=offset (rename_parameters f P) (rn f c) (rn f d) (rn f x) (rn f y).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma row_ren P c d E F i x y f:rename_formula f (row P c d E F i x y)=
 row (rename_parameters f P) (rn f c) (rn f d) (rn f E) (rn f F) (rn f i) (rn f x) (rn f y).
Proof. unfold row;cbn [rename_formula];rewrite !fact_rename,offset_ren;reflexivity. Qed.
Lemma row_sub P c d E F i x y f:subst_formula f (row P c d E F i x y)=
 row (subst_parameters f P) (sb f c) (sb f d) (sb f E) (sb f F) (sb f i) (sb f x) (sb f y).
Proof. unfold row,offset;cbn [subst_formula];rewrite !fact_subst,ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Lemma mapped_rename P c d E F f:rename_formula f (mapped P c d E F)=
 mapped (rename_parameters f P) (rn f c) (rn f d) (rn f E) (rn f F).
Proof. unfold mapped;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,row_ren,up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma mapped_subst P c d E F f:subst_formula f (mapped P c d E F)=
 mapped (subst_parameters f P) (sb f c) (sb f d) (sb f E) (sb f F).
Proof. unfold mapped;rewrite ArithmeticUniversalBlocks.block_subst,row_sub,up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma mapped_bounded P c d E F:bounded (mapped P c d E F).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Definition lookup G P c d E F i x y (paired:derives G (mapped P c d E F))
 (left:derives G (get (source_table P) (source_bound P) E i x))
 (right:derives G (get (target_table P) (target_bound P) F i y)):derives G (offset P c d x y).
Proof.
 pose (a:=fun j=>match j with 0=>y|1=>x|_=>i end).
 assert (bounds:forall j,j<3->derives G (Le (a j) (box P))).
 { intros [|[|[|j]]] hj;try lia;unfold a,box.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [F;i;y] 2 right)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [E;i;x] 2 left)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [E;i;x] 1 left)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 _ _ _ a bounds paired) as h.
 rewrite row_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ h left) right).
Defined.
Definition empty G P c d (h:derives G (conditions P)):derives G (mapped P c d (atom GEmpty) (atom GEmpty)).
Proof.
 pose proof (push 3 (box P) G _ (source_model _ _ h)) as m;unfold raise in m;rewrite ArithmeticHereditaryFacts.model_rename in m.
 apply introduce,imp_intro,imp_intro,false_elim;eapply ArithmeticEnvironmentScopeCases.empty_get;[do 2 apply under;exact m|apply under,here].
Defined.
Local Abbreviation clause0:=ArithmeticHereditaryProgram.get_zero.
Local Abbreviation clauseS:=ArithmeticHereditaryProgram.get_successor.
Local Abbreviation op:= (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet).
Definition added G P c d E F a b i x y (h:derives G (conditions P))
 (old:derives G (mapped P c d E F)) (entry:derives G (offset P c d a b))
 (gx:derives G (get (source_table P) (source_bound P) (ext E a) i x))
 (gy:derives G (get (target_table P) (target_bound P) (ext F b) i y)):
 derives G (offset P c d x y).
Proof.
 pose (w:=source_bound P);pose (R:=base_table P);pose (r:=Succ (base_bound P));pose (T:=source_table P).
 eapply ArithmeticHereditaryFacts.cases;[|exact (source_model _ _ h)|exact gx]. split;[|split;[|exact tt]].
 - pose proof (push 2 w G _ (target_model _ _ h)) as m;unfold raise in m;rewrite ArithmeticHereditaryFacts.model_rename in m.
   pose proof (push 2 w G _ entry) as ob;unfold raise in ob;rewrite offset_ren in ob.
   pose proof (push 2 w G _ gy) as yy;unfold raise in yy;rewrite fact_rename in yy;cbn [map] in yy;rewrite ArithmeticBinaryConstructors.binary_rename in yy.
   unfold ArithmeticRelativeHornCases.branch,raise;rewrite offset_ren.
   match goal with |-derives ?J _=> let args:=constr:(ArithmeticRelativeHornArguments.argument J clause0 R r T (Succ w) op
    [ext (Var 0) (Var 1);Zero;Var 1] [ext E a;i;x]) in
    pose proof (args 0 eq_refl (here _ _)) as ee;pose proof (args 1 eq_refl (here _ _)) as ei;pose proof (args 2 eq_refl (here _ _)) as ex end.
   cbn [nth] in ee,ei,ex;unfold up in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
   match goal with |-derives ?J _=>assert (zy:derives J (get (target_table (up_parameters 2 P)) (target_bound (up_parameters 2 P)) (ext (up 2 F) (up 2 b)) Zero (up 2 y)))
     by (eapply ArithmeticFactTransport.transport;[|apply under;exact yy];split;[apply eq_reflexivity|split;[apply symmetry;exact ei|split;[apply eq_reflexivity|exact tt]]]) end.
   eapply ArithmeticFactTransport.transport;[|apply under;exact ob].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|split;[|exact tt]]]].
   + eapply transitivity;[apply symmetry;eapply ArithmeticBinaryConstructors.binary_second;exact ee|exact ex].
   + apply symmetry;eapply ArithmeticEnvironmentLookupViews.zero_value;[apply under;exact m|exact zy].
 - pose proof (push 4 w G _ (target_model _ _ h)) as m;unfold raise in m;rewrite ArithmeticHereditaryFacts.model_rename in m.
   pose proof (push 4 w G _ old) as prior;unfold raise in prior;rewrite mapped_rename in prior.
   pose proof (push 4 w G _ gy) as yy;unfold raise in yy;rewrite fact_rename in yy;cbn [map] in yy;rewrite ArithmeticBinaryConstructors.binary_rename in yy.
   unfold ArithmeticRelativeHornCases.branch,raise;rewrite offset_ren.
   match goal with |-derives ?J _=> let args:=constr:(ArithmeticRelativeHornArguments.argument J clauseS R r T (Succ w) op
    [ext (Var 0) (Var 1);Succ (Var 2);Var 3] [ext E a;i;x]) in
    pose proof (args 0 eq_refl (here _ _)) as ee;pose proof (args 1 eq_refl (here _ _)) as ei;pose proof (args 2 eq_refl (here _ _)) as ex;
    pose proof (ArithmeticRelativeHornArguments.recursive_premise J clauseS R r T (Succ w) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [ext E a;i;x])
     0 op [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as prev end.
   cbn [nth] in ee,ei,ex;unfold up in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
   eapply (lookup _ (up_parameters 4 P) (up 4 c) (up 4 d) (up 4 E) (up 4 F) (Var 2));[apply under;exact prior| |].
   + eapply ArithmeticFactTransport.transport;[|exact prev];split;[eapply ArithmeticBinaryConstructors.binary_first;exact ee|split;[apply eq_reflexivity|split;[exact ex|exact tt]]].
   + eapply ArithmeticEnvironmentLookupViews.successor_view;[apply under;exact m|].
     eapply ArithmeticFactTransport.transport;[|apply under;exact yy];split;[apply eq_reflexivity|split;[apply symmetry;exact ei|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition append G P c d E F a b (h:derives G (conditions P)) (old:derives G (mapped P c d E F))
 (entry:derives G (offset P c d a b)):derives G (mapped P c d (ext E a) (ext F b)).
Proof.
 pose (w:=box P).
 pose proof (push 3 w G _ h) as m;unfold raise in m;rewrite conditions_rename in m.
 pose proof (push 3 w G _ old) as prior;unfold raise in prior;rewrite mapped_rename in prior.
 pose proof (push 3 w G _ entry) as image;unfold raise in image;rewrite offset_ren in image.
 unfold mapped,up;rewrite !ArithmeticBinaryConstructors.binary_rename;apply introduce,imp_intro,imp_intro.
 eapply added;[do 2 apply under;exact m|do 2 apply under;exact prior|do 2 apply under;exact image|apply under,here|apply here].
Defined.
End ArithmeticFusedCapturedReindexEntries.
Print Assumptions ArithmeticFusedCapturedReindexEntries.lookup.
Print Assumptions ArithmeticFusedCapturedReindexEntries.append.
