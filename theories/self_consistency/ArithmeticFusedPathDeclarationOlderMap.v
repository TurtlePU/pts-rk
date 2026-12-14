(** For a declaration older than the deleted variable, the source and
    target classifiers are adjacent weakenings of the same declaration
    in the original root context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftProgram ArithmeticClauseFormula ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFusedSymbolicOffsetRoot.
Module ArithmeticFusedPathDeclarationOlderMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation sn:=subst_term. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Definition pair F n j D i T a V:=And (sc F n a)(And (off F Zero j a V)(And(off F Zero(Succ j)a T)(get (dst F)D i V))).
Lemma pair_ren F n j D i T a V f:rename_formula f(pair F n j D i T a V)=
 pair (O.rename_parameters f F)(rn f n)(rn f j)(rn f D)(rn f i)(rn f T)(rn f a)(rn f V).
Proof. unfold pair;cbn [rename_formula];rewrite ArithmeticTypingOffsetOrigin.type_scope_rename,!ArithmeticTypingOffsetOrigin.offset_rename,fact_rename;reflexivity. Qed.
Lemma pair_sub F n j D i T a V f:subst_formula f(pair F n j D i T a V)=
 pair (O.subst_parameters f F)(sn f n)(sn f j)(sn f D)(sn f i)(sn f T)(sn f a)(sn f V).
Proof. unfold pair,sc;cbn [subst_formula];rewrite !fact_subst,!ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Definition package F n j D i T:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (O.offset_bound F)
 (pair (O.up_parameters 2 F)(up 2 n)(up 2 j)(up 2 D)(up 2 i)(up 2 T)(Var 1)(Var 0)).
Lemma package_ren F n j D i T f:rename_formula f(package F n j D i T)=
 package(O.rename_parameters f F)(rn f n)(rn f j)(rn f D)(rn f i)(rn f T).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,pair_ren,O.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma package_sub F n j D i T f:subst_formula f(package F n j D i T)=
 package(O.subst_parameters f F)(sn f n)(sn f j)(sn f D)(sn f i)(sn f T).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,pair_sub,O.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bounded_package F n j D i T:bounded(package F n j D i T).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold pair,sc;repeat first [apply fact_bounded|apply ArithmeticOffsetShiftProgram.fact_bounded|apply bounded_and]. Qed.
Definition pack G F n j D i T a V (w:derives G(pair F n j D i T a V)):derives G(package F n j D i T).
Proof.
 pose(p:=fun z:nat=>match z with 0=>V|_=>a end).
 pose(h:=and_left _ _ _ (and_right _ _ _ w)).
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ p).
 - intros [|[|z]] sz;try lia;[exact (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero j a V 3 h)|exact (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero j a V 2 h)].
 - rewrite pair_sub,O.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact w.
Qed.
Definition open0 G F n j D i T X (w:derives G(package F n j D i T))
 (go:forall J f a V,mv G J f->derives J(pair(O.rename_parameters f F)(rn f n)(rn f j)(rn f D)(rn f i)(rn f T)a V)->derives J(rename_formula f X)):
 derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact w];unfold ArithmeticQuantifierBlocks.raise.
 eapply (go _ (fun z=>2+z)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 2 G(O.offset_bound F)_));apply here. Defined.

Definition point Q F n j C D i T:=Imp(Le j i)(Imp(get Q C(Succ i)T)(package F n j D i T)).
Definition tracked Q F n j C D:=ArithmeticBoundedQuantifierBlocks.alls 2 (syntax_bound Q)
 (point (up_parameters 2 Q)(O.up_parameters 2 F)(up 2 n)(up 2 j)(up 2 C)(up 2 D)(Var 1)(Var 0)).
Lemma point_ren Q F n j C D i T f:rename_formula f(point Q F n j C D i T)=
 point(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(rn f j)(rn f C)(rn f D)(rn f i)(rn f T).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,package_ren;reflexivity. Qed.
Lemma point_sub Q F n j C D i T f:subst_formula f(point Q F n j C D i T)=
 point(subst_parameters f Q)(O.subst_parameters f F)(sn f n)(sn f j)(sn f C)(sn f D)(sn f i)(sn f T).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,package_sub;reflexivity. Qed.
Lemma tracked_ren Q F n j C D f:rename_formula f(tracked Q F n j C D)=tracked(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(rn f j)(rn f C)(rn f D).
Proof. unfold tracked;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,O.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma tracked_sub Q F n j C D f:subst_formula f(tracked Q F n j C D)=tracked(subst_parameters f Q)(O.subst_parameters f F)(sn f n)(sn f j)(sn f C)(sn f D).
Proof. unfold tracked;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,O.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bounded_tracked Q F n j C D:bounded(tracked Q F n j C D).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat first [apply bounded_imp|apply bounded_package|apply fact_bounded|constructor]. Qed.
Definition at_lookup G Q F n j C D i T (old:derives G(tracked Q F n j C D))(above:derives G(Le j i))(lk:derives G(get Q C(Succ i)T)):
 derives G(package F n j D i T).
Proof.
 pose(v:=fun z:nat=>match z with 0=>T|_=>i end).
 assert (fit:forall k,k<2->derives G(Le(v k)(syntax_bound Q))).
 { intros [|[|k]] h;try lia;[|apply ArithmeticCallBounds.forget_successor];apply ArithmeticDiscreteOrder.reflects;
 [exact (field_bound _ _ _ Lookup[C;Succ i;T]2 lk)|exact (field_bound _ _ _ Lookup[C;Succ i;T]1 lk)]. }
 pose proof(ArithmeticUniversalBlocks.assigned 2 G _ _ v fit old) as h.
 rewrite point_sub,parameters_assign,O.parameters_assign,!ArithmeticLocalAssignments.assign_up in h;exact (imp_elim _ _ _ (imp_elim _ _ _ h above)lk).
Qed.
Definition introduce G Q F n j C D
 (go:forall J f i T,mv G J f->derives J(Le(rn f j)i)->derives J(get(rename_parameters f Q)(rn f C)(Succ i)T)->
 derives J(package(O.rename_parameters f F)(rn f n)(rn f j)(rn f D)i T)):
 derives G(tracked Q F n j C D).
Proof. unfold tracked;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (go _ (fun z=>2+z)(Var 1)(Var 0));[intros X h;apply under,under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply under,here|apply here]. Qed.
End ArithmeticFusedPathDeclarationOlderMap.
Print Assumptions ArithmeticFusedPathDeclarationOlderMap.at_lookup.
