(** A bounded certificate for an arbitrary retained declaration. The
    lookup names the target variable classifier. Its origin names the
    physical annotation read, its distance, and every needed weakening. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks
 ArithmeticQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetSubstitutionSyntax ArithmeticDiscreteOrder ArithmeticFusedSymbolicDeclarationOrigin.
Module ArithmeticFusedSymbolicDeclarationPackage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation place:=ArithmeticFusedSymbolicDeclarationOrigin.place. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation get F E i V:=(fact(out_original F)(Succ(out_bound F)) Lookup [E;i;V]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let hh:=constr:(and_right _ _ _ h) in field hh].
Definition point F n j u T E i (p:nat->term):=And(place F p (p 7)n j u T(p 8))(get F E i(p 8)).
Definition package F n j u T E i:=ArithmeticBoundedQuantifierBlocks.exists_block 9 (offset_bound F)
 (point(up_parameters 9 F)(up 9 n)(up 9 j)(up 9 u)(up 9 T)(up 9 E)(up 9 i)Var).
Lemma point_ren F n j u T E i p f:rename_formula f(point F n j u T E i p)=point(rename_parameters f F)(rn f n)(rn f j)(rn f u)(rn f T)(rn f E)(rn f i)(ren f p).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedSymbolicDeclarationOrigin.place_ren,fact_rename;reflexivity. Qed.
Lemma point_sub F n j u T E i p f:subst_formula f(point F n j u T E i p)=point(subst_parameters f F)(subst_term f n)(subst_term f j)(subst_term f u)
 (subst_term f T)(subst_term f E)(subst_term f i)(sub f p).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedSymbolicDeclarationOrigin.place_sub,fact_subst;reflexivity. Qed.
Lemma point_ext F n j u T E i p q (e:forall z,z<9->p z=q z):point F n j u T E i p=point F n j u T E i q.
Proof. unfold point;rewrite (e 7),(e 8) by lia;f_equal;apply ArithmeticFusedSymbolicDeclarationOrigin.place_ext;intros;apply e;lia. Qed.
Lemma package_ren F n j u T E i f:rename_formula f(package F n j u T E i)=package(rename_parameters f F)(rn f n)(rn f j)(rn f u)(rn f T)(rn f E)(rn f i).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply point_ext;intros z h;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h. Qed.
Lemma package_sub F n j u T E i f:subst_formula f(package F n j u T E i)=package(subst_parameters f F)(subst_term f n)(subst_term f j)(subst_term f u)
 (subst_term f T)(subst_term f E)(subst_term f i).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply point_ext;intros z h;apply ArithmeticGroundHornSyntax.lifts_before;exact h. Qed.
Lemma bounded_package F n j u T E i:bounded(package F n j u T E i).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold point;apply bounded_and;[apply ArithmeticFusedSymbolicDeclarationOrigin.bounded_place|apply fact_bounded]. Qed.
Definition pack G F n j u T E i p d V (m:derives G(ArithmeticTypingOffsetSetup.conditions F))
 (old:derives G(place F p d n j u T V))(lk:derives G(get F E i V)):derives G(package F n j u T E i).
Proof.
 pose (q:=fun z=>match z with 7=>d|8=>V|_=>p z end).
 pose(b:=and_left _ _ _ old). pose (line:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ b))).
 pose (orig:=and_left _ _ _ line). pose (last:=and_right _ _ _ line).
 pose (ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ m).
 pose (cover:=transitive _ _ _ _ (ArithmeticTypingOffsetModels.source_input_bound _ _ m)(ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ ms)).
 pose (raw:=fun l=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [p 1;p 2;p 3;p 4] l orig))cover).
 pose (read:=fun l=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _
 (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[p 0;p 4;p 5;p 6] l last))cover).
 pose (ov:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))))).
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 9 _ _ q).
 - intros [|[|[|[|[|[|[|[|[|z]]]]]]]]] h;try lia;
 [exact (read 0)|exact (raw 0)|exact (raw 1)|exact (raw 2)|exact (raw 3)|exact (read 2)|exact (read 3)|
 exact (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero d (p 6)V 1 ov)|exact (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero d (p 6)V 3 ov)].
 - rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up.
   assert (pq:derives G(point F n j u T E i q)).
   { apply and_intro;[|exact lk]. change (derives G(place F q d n j u T V)).
     rewrite (ArithmeticFusedSymbolicDeclarationOrigin.place_ext F q p d n j u T V);[exact old|intros [|[|[|[|[|[|[|z]]]]]]] l;try lia;reflexivity]. }
   eapply eq_rect;[exact pq|apply point_ext;intros a h;symmetry;apply ArithmeticLocalAssignments.assign_before;exact h].
Qed.
Definition open0 G F n j u T E i X (pkg:derives G(package F n j u T E i))
 (go:forall J f p,mv G J f->derives J(point(rename_parameters f F)(rn f n)(rn f j)(rn f u)(rn f T)(rn f E)(rn f i)p)->derives J(rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pkg];unfold ArithmeticQuantifierBlocks.raise.
 eapply (go _ (fun a=>9+a)Var (ArithmeticSourceModelWitnesses.under_block 9 G (offset_bound F)_));apply here. Defined.
End ArithmeticFusedSymbolicDeclarationPackage.
Print Assumptions ArithmeticFusedSymbolicDeclarationPackage.pack.
