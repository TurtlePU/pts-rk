(** Advance the target lookup attached to a retained declaration at the
    same time as its source classifier. The next classifier is bounded by
    the offset table even when its normalized typing has not yet appeared. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCarrier ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicDeclarationPackage ArithmeticFusedSymbolicVariableDepth
 ArithmeticOffsetContextSetup ArithmeticOffsetLookupBudget ArithmeticOffsetLookupOperations ArithmeticLookupConstructors ArithmeticModelCarrier ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicDeclarationStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation place:=ArithmeticFusedSymbolicDeclarationOrigin.place. Local Abbreviation pkg:=ArithmeticFusedSymbolicDeclarationPackage.package. Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation get F E i b:=(fact(out_original F)(Succ(out_bound F))Lookup[E;i;b]). Local Abbreviation code F t:=(fact(out_original F)(Succ(out_bound F))Code[t]).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition ix (older:bool)i:=if older then Succ i else Zero.
Definition parent (older:bool)F E b i V:=if older then And(code F b)(get F E i V) else And(code F E)(Eq V b).
Lemma parent_ren o F E b i V f:rename_formula f(parent o F E b i V)=parent o(rename_parameters f F)(rn f E)(rn f b)(rn f i)(rn f V).
Proof. destruct o;unfold parent;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition head G F E b i V (m:derives G(conditions F))(space:derives G(Le(xt E b)(context_bound F)))
 (idx:derives G(Le i(scope_bound F)))(val:derives G(Le V(offset_bound F))):derives G(Le(invoke Lookup[xt E b;i;V])(out_bound F)).
Proof.
 eapply (ArithmeticOffsetLookupOperations.head_bound G(substitutions F)(scope_bound F)(out_bound F)E b i V).
 - eapply transitive;[apply ArithmeticOffsetLookupBudget.dominates|exact (ArithmeticOffsetContextSetup.head_capacity _ _ (context_conditions _ _ m))].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact space].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact space].
 - eapply transitive;[exact idx|apply ArithmeticAdditionCancellation.extend_right].
 - exact val.
Qed.
Definition prolong G older F p d n j u T V y T1 E b i (m:derives G(conditions F))(cap:derives G(Le(Succ n)(amount F)))
 (space:derives G(Le(xt E b)(context_bound F)))(idx:derives G(Le(ix older i)(scope_bound F)))
 (loc:derives G(place F p d n j u T V))(us:derives G(sh F Zero u y))(ts:derives G(sh F Zero T T1))
 (old:derives G(parent older F E b i V)):derives G(pkg F(Succ n)(Succ j)y T1(xt E b)(ix older i)).
Proof.
 pose (d1:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ loc))))cap).
 eapply (ArithmeticFusedSymbolicDeclarationOrigin.extend G F p d n j u T V y T1);[exact m|exact d1|exact loc|exact us|exact ts|].
 intros J f V1 move shift next. rewrite ArithmeticFusedSymbolicDeclarationPackage.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose(P:=rename_parameters f F). pose proof(move _ m) as mm;rewrite conditions_rename in mm.
 pose proof(move _ old) as par;rewrite parent_ren in par. pose proof(move _ space) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
 pose (s:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticTypingOffsetInsertion.raw_target _ _ mm)
 (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (substitution_conditions _ _ mm))(target_original _ _ mm)shift).
 pose (offV:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ next))))).
 pose (bound:=head J P(rn f E)(rn f b)(rn f(ix older i)) V1 mm ee (move _ idx)
 (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero(Succ(rn f d)) (rn f(p 6))V1 3 offV)).
 eapply ArithmeticFusedSymbolicDeclarationPackage.pack;[exact mm|exact next|]. destruct older.
 - eapply ArithmeticLookupConstructors.successor;[exact (target_original _ _ mm)|exact (and_left _ _ _ par)|exact (and_right _ _ _ par)|exact s|exact bound].
 - pose (same:=and_right _ _ _ par);eapply ArithmeticLookupConstructors.zero;[exact (target_original _ _ mm)|exact (and_left _ _ _ par)|
  eapply ArithmeticFactTransport.transport;[|exact s];eqs|exact bound].
Qed.
Definition older G F n j u T y T1 E b i (m:derives G(conditions F))(cap:derives G(Le(Succ n)(amount F)))
 (space:derives G(Le(xt E b)(context_bound F)))(idx:derives G(Le(Succ i)(scope_bound F)))
 (loc:derives G(pkg F n j u T E i))(us:derives G(sh F Zero u y))(ts:derives G(sh F Zero T T1))(cb:derives G(code F b)):
 derives G(pkg F(Succ n)(Succ j)y T1(xt E b)(Succ i)).
Proof. eapply ArithmeticFusedSymbolicDeclarationPackage.open0;[exact loc|];intros J f p move base.
 rewrite ArithmeticFusedSymbolicDeclarationPackage.package_ren;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ m) as mm;rewrite conditions_rename in mm. pose proof(move _ space) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
 pose proof(move _ us) as uu;rewrite ArithmeticTypingOffsetOrigin.shifted_rename in uu. pose proof(move _ ts) as tt;rewrite ArithmeticTypingOffsetOrigin.shifted_rename in tt.
 pose proof(move _ cb) as cc;rewrite fact_rename in cc.
 eapply (prolong J true (rename_parameters f F)p(p 7)(rn f n)(rn f j)(rn f u)(rn f T)(p 8)(rn f y)(rn f T1)(rn f E)(rn f b)(rn f i));
 [exact mm|exact (move _ cap)|exact ee|exact (move _ idx)|exact (and_left _ _ _ base)|exact uu|exact tt|apply and_intro;[exact cc|exact (and_right _ _ _ base)]].
Qed.
Definition fresh G F p y T1 E (m:derives G(conditions F))(cap:derives G(Le(Succ(p 0))(amount F)))
 (space:derives G(Le(xt E(p 6))(context_bound F)))(base:derives G(ArithmeticFusedSymbolicDeclarationOrigin.basis F p))
 (us:derives G(sh F Zero(p 2)y))(ts:derives G(sh F Zero(p 3)T1))(ce:derives G(code F E)):
 derives G(pkg F(Succ(p 0))(Succ(p 1))y T1(xt E(p 6))Zero).
Proof. exact (prolong G false F p Zero(p 0)(p 1)(p 2)(p 3)(p 6)y T1 E(p 6)Zero m cap space (zero _ _)
 (ArithmeticFusedSymbolicDeclarationOrigin.initial _ _ _ m base)us ts (and_intro _ _ _ ce (eq_reflexivity _ _))). Qed.
End ArithmeticFusedSymbolicDeclarationStep.
Print Assumptions ArithmeticFusedSymbolicDeclarationStep.older.
Print Assumptions ArithmeticFusedSymbolicDeclarationStep.fresh.
