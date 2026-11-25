(** A bounded pointwise map has a unique output at every cutoff. In particular,
    the selected zero-cutoff map has the very tail returned by compact EnvShift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftFunctionality
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapView ArithmeticEnvironmentMapSeed.
Module ArithmeticFusedIndexedLiftMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module M:=ArithmeticEnvironmentMapProgram.ArithmeticEnvironmentMapProgram.
Module H:=ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation nil0:=(atom GEmpty).
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Definition point P E k F Y:=Imp (mapped P k E F) (Imp (mapped P k E Y) (Eq F Y)).
Definition at_code P E:=alls 3 (map_bound P) (point (up_parameters 3 P) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_ren P E k F Y f:rename_formula f (point P E k F Y)=point (rename_parameters f P) (rn f E) (rn f k) (rn f F) (rn f Y).
Proof. unfold point;cbn [rename_formula];rewrite !mapped_rename;reflexivity. Qed.
Lemma point_sub P E k F Y f:subst_formula f (point P E k F Y)=point (subst_parameters f P) (sb f E) (sb f k) (sb f F) (sb f Y).
Proof. unfold point;cbn [subst_formula];rewrite !mapped_subst;reflexivity. Qed.
Lemma at_ren P E f:rename_formula f (at_code P E)=at_code (rename_parameters f P) (rn f E).
Proof. unfold at_code;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_sub P E f:subst_formula f (at_code P E)=at_code (subst_parameters f P) (sb f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_inst P E:inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_sub,parameters_inst;reflexivity. Qed.
Lemma property_ren P f:rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_ren,parameters_shift;reflexivity. Qed.
Lemma past_property P:past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Lemma at_bounded P E:bounded (at_code P E).
Proof. apply alls_bounded;unfold point;repeat apply bounded_imp;try apply ArithmeticCheckerFacts.fact_bounded;constructor. Qed.
Definition use_at G P E k F Y (ih:derives G (at_code P E)) (a:derives G (mapped P k E F)) (b:derives G (mapped P k E Y)):
 derives G (Eq F Y).
Proof.
 pose (v:=fun j=>match j with 0=>Y|1=>F|_=>k end).
 assert (fit:forall j,j<3->derives G (Le (v j) (map_bound P))).
 { intros [|[|[|j]]] hj;cbn [v];try lia;apply ArithmeticDiscreteOrder.reflects;
 [exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [k;E;Y] 2 b)|exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [k;E;F] 2 a)|
 exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [k;E;F] 0 a)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 _ _ _ v fit ih) as h;rewrite point_sub,parameters_assign,ArithmeticLocalAssignments.assign_up in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ h a) b).
Defined.
Definition empty G P k Y (m:derives G (conditions P)) (h:derives G (mapped P k nil0 Y)):derives G (Eq nil0 Y).
Proof.
 eapply M.cases;[|exact (map_model G P m)|exact h];split;[|split;[|exact tt]].
 - unfold branch,raise;cbn [rename_formula];match goal with |-derives ?C _=>exact
   (H.argument C M.empty_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
    [Var 0;nil0;nil0] [k;nil0;Y] 2 eq_refl (here _ _)) end.
 - unfold branch;apply false_elim;match goal with |-derives ?C _=>pose proof
   (H.argument C M.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (Succ (map_bound P)) Context
    [Var 0;ext (Var 1) (Var 3);ext (Var 2) (Var 4)] [k;nil0;Y] 1 eq_refl (here _ _)) as he end.
   cbn [nth] in he;unfold ext,binary in he;eapply ArithmeticTreeDeductions.unary_small with (i:=tag_number GEmpty);[cbn;lia|exact he].
Defined.
Definition node G P k E a F b Y (m:derives G (conditions P)) (ih:derives G (at_code P E))
 (mf:derives G (mapped P k E F)) (sh:derives G (shifted P k a b)) (my:derives G (mapped P k (ext E a) Y)):
 derives G (Eq (ext F b) Y).
Proof.
 pose (lim:=map_bound P).
 pose proof (push 2 lim G _ m) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 lim G _ ih) as ii;unfold raise in ii;rewrite at_ren in ii.
 pose proof (push 2 lim G _ mf) as ff;unfold raise in ff;rewrite mapped_rename in ff.
 pose proof (push 2 lim G _ sh) as ss;unfold raise in ss;rewrite shifted_rename in ss.
 pose proof (ArithmeticEnvironmentMapView.node_view G _ _ _ _ k E a Y (map_model _ _ m) my) as pair.
 eapply (eliminate 2 lim);[|exact pair];unfold raise;cbn [rename_formula];rewrite binary_rename.
 eapply ArithmeticEquality.transitivity;[apply binary_equal|apply symmetry;eapply and_left;apply here].
 - eapply use_at;[apply under;exact ii|apply under;exact ff|eapply and_left;eapply and_right;apply here].
 - eapply ArithmeticShiftFunctionality.shift_unique;[eapply (completion_model _ (up_parameters 2 P));apply under;exact mm|
   apply under;exact ss|eapply and_right;eapply and_right;apply here].
Defined.
Local Abbreviation head P:= (Succ (map_bound P)).
Local Abbreviation args C cl P:= (H.argument C cl (completion_table P) (Succ (completion_bound P)) (map_table P) (head P) Context).
Definition step G P E k F Y (m:derives G (conditions P)) (ih:derives G (before (property P) E))
 (mf:derives G (mapped P k E F)) (my:derives G (mapped P k E Y)):derives G (Eq F Y).
Proof.
 eapply M.cases;[|exact (map_model _ _ m)|exact mf];split;[|split;[|exact tt]].
 - pose proof (push 1 (map_bound P) G _ m) as mm;unfold raise in mm;rewrite conditions_rename in mm.
   pose proof (push 1 (map_bound P) G _ my) as yy;unfold raise in yy;rewrite mapped_rename in yy.
   unfold branch,raise;cbn [rename_formula].
   match goal with |-derives ?C _=>let aa:=constr:(args C M.empty_rule P [Var 0;nil0;nil0] [k;E;F]) in
   pose proof (aa 1 eq_refl (here _ _)) as he;pose proof (aa 2 eq_refl (here _ _)) as hf end.
   eapply ArithmeticEquality.transitivity;[apply symmetry;exact hf|].
   eapply (empty _ (up_parameters 1 P) (up 1 k));[apply under;exact mm|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact yy];split;[apply eq_reflexivity|split;[apply symmetry;exact he|split;[apply eq_reflexivity|exact tt]]].
 - pose proof (push 5 (map_bound P) G _ m) as mm;unfold raise in mm;rewrite conditions_rename in mm.
   pose proof (push 5 (map_bound P) G _ ih) as ii;unfold raise in ii;rewrite before_rename,property_ren in ii.
   pose proof (push 5 (map_bound P) G _ my) as yy;unfold raise in yy;rewrite mapped_rename in yy.
   unfold branch,raise;cbn [rename_formula].
   match goal with |-derives ?C _=>let aa:=constr:(args C M.extension_rule P [Var 0;ext (Var 1) (Var 3);ext (Var 2) (Var 4)] [k;E;F]) in
   pose proof (aa 0 eq_refl (here _ _)) as ek;pose proof (aa 1 eq_refl (here _ _)) as he;pose proof (aa 2 eq_refl (here _ _)) as hf;
   pose proof (H.recursive_premise C M.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (head P)
    (M.query k E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as tail;
   pose proof (H.external_premise C M.extension_rule (completion_table P) (Succ (completion_bound P)) (map_table P) (head P)
    (M.query k E F) 0 Shift [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as sh end.
   eapply ArithmeticEquality.transitivity;[apply symmetry;exact hf|].
   eapply (node _ (up_parameters 5 P) (Var 0) (Var 1) (Var 3) (Var 2) (Var 4));[apply under;exact mm| |exact tail|exact sh|].
   + rewrite <-property_inst;eapply use_row;[apply under;exact ii|eapply right_equality;[exact he|apply first_bound]].
   + eapply ArithmeticFactTransport.transport;[|apply under;exact yy];split;[apply symmetry;exact ek|split;[apply symmetry;exact he|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition all_maps G P (m:derives G (conditions P)):derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite conditions_rename in mm.
 apply all_intro,imp_intro.
 assert (ih:derives (past (property P)::map shift_formula G) (before (property (rename_parameters Datatypes.S P)) (Var 0)))
 by (rewrite <-past_property;apply here).
 pose proof (under _ (past (property P)) _ mm) as dm.
 match goal with |-derives ?C _=>pose proof (push 3 (shift_term (map_bound P)) C _ ih) as ii;
   pose proof (push 3 (shift_term (map_bound P)) C _ dm) as md end.
 unfold raise in ii,md;rewrite before_rename,property_ren in ii;rewrite conditions_rename in md.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply step;[do 2 apply under;exact md|do 2 apply under;exact ii|apply under,here|apply here].
Defined.
Definition unique G P k E F Y (m:derives G (conditions P)) (mf:derives G (mapped P k E F)) (my:derives G (mapped P k E Y)):
 derives G (Eq F Y).
Proof. pose proof (all_elim _ _ E (all_maps _ _ m)) as h;rewrite property_inst in h;exact (use_at _ _ _ _ _ _ h mf my). Defined.
Definition compact G P E Y F (m:derives G (conditions P)) (hy:derives G (envshift P E Y)) (mf:derives G (mapped P Zero E F)):
 derives G (Eq Y F).
Proof. eapply unique;[exact m|exact (ArithmeticEnvironmentMapSeed.from_shift _ _ _ _ m hy)|exact mf]. Defined.
End ArithmeticFusedIndexedLiftMap.
Print Assumptions ArithmeticFusedIndexedLiftMap.unique.
Print Assumptions ArithmeticFusedIndexedLiftMap.compact.
