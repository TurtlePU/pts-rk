(** The declarations below the removed variable are exactly the binders
    retained on descent. This bounded map assigns each such source lookup
    its original annotation observation and its target lookup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCallBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRows ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicDeclarationPackage ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicOffsetRoot ArithmeticSelectedDeclarationTransport ArithmeticTypedSourceTransfer.
Module ArithmeticFusedSymbolicDeclarationMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation pkg:=ArithmeticFusedSymbolicDeclarationPackage.package.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation get Q C i t:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;t]). Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition point Q F n j u C E i T:=Imp (Le(Succ i)j)(Imp(get Q C i T)(pkg F n j u T E i)).
Definition mapped Q F n j u C E:=ArithmeticBoundedQuantifierBlocks.alls 2 (syntax_bound Q)
 (point(up_parameters 2 Q)(O.up_parameters 2 F)(up 2 n)(up 2 j)(up 2 u)(up 2 C)(up 2 E)(Var 1)(Var 0)).
Lemma point_ren Q F n j u C E i T f:rename_formula f(point Q F n j u C E i T)=
 point(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(rn f j)(rn f u)(rn f C)(rn f E)(rn f i)(rn f T).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,ArithmeticFusedSymbolicDeclarationPackage.package_ren;reflexivity. Qed.
Lemma point_sub Q F n j u C E i T f:subst_formula f(point Q F n j u C E i T)=
 point(subst_parameters f Q)(O.subst_parameters f F)(sub f n)(sub f j)(sub f u)(sub f C)(sub f E)(sub f i)(sub f T).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticFusedSymbolicDeclarationPackage.package_sub;reflexivity. Qed.
Lemma mapped_ren Q F n j u C E f:rename_formula f(mapped Q F n j u C E)=mapped(rename_parameters f Q)(O.rename_parameters f F)(rn f n)(rn f j)(rn f u)(rn f C)(rn f E).
Proof. unfold mapped;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,O.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma mapped_sub Q F n j u C E f:subst_formula f(mapped Q F n j u C E)=mapped(subst_parameters f Q)(O.subst_parameters f F)(sub f n)(sub f j)(sub f u)(sub f C)(sub f E).
Proof. unfold mapped;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,O.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bounded_map Q F n j u C E:bounded(mapped Q F n j u C E).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply ArithmeticFusedSymbolicDeclarationPackage.bounded_package]]. Qed.
Definition at_index G Q F n j u C E i T (map0:derives G(mapped Q F n j u C E))(below:derives G(Le(Succ i)j))(lk:derives G(get Q C i T)):derives G(pkg F n j u T E i).
Proof.
 pose (p:=fun z:nat=>match z with 0=>T|_=>i end).
 assert (fit:forall z,z<2->derives G(Le(p z)(syntax_bound Q))) by
 (intros [|[|z]] h;try lia;apply ArithmeticDiscreteOrder.reflects;[exact (field_bound _ _ _ Lookup[C;i;T]2 lk)|exact (field_bound _ _ _ Lookup[C;i;T]1 lk)]).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G _ _ p fit map0) as h;rewrite point_sub,parameters_assign,O.parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ h below)lk).
Qed.
Definition introduce G Q F n j u C E
 (go:forall J f i T,mv G J f->derives J(Le(Succ i)(rn f j))->derives J(get (rename_parameters f Q)(rn f C)i T)->
 derives J(pkg (O.rename_parameters f F)(rn f n)(rn f j)(rn f u)T(rn f E)i)):derives G(mapped Q F n j u C E).
Proof. unfold mapped;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (go _ (fun z=>2+z)(Var 1)(Var 0));[intros a h;apply under,under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply under,here|apply here]. Qed.
Definition initial G Q F n u C E:derives G(mapped Q F n Zero u C E).
Proof. apply introduce;intros J f i T m cut lk;apply false_elim;eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible J i)|exact (transitive _ _ _ _ cut (zero _ _))]. Qed.
Definition change_index G F n j u T E i k (m:derives G(ArithmeticTypingOffsetSetup.conditions F))(eq0:derives G(Eq i k))(old:derives G(pkg F n j u T E i)):derives G(pkg F n j u T E k).
Proof.
 eapply ArithmeticFusedSymbolicDeclarationPackage.open0;[exact old|];intros J f p move b;rewrite ArithmeticFusedSymbolicDeclarationPackage.package_ren.
 pose proof(move _ m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm. pose proof(move _ eq0) as ee;cbn [rename_formula] in ee.
 eapply ArithmeticFusedSymbolicDeclarationPackage.pack;[exact mm|exact (and_left _ _ _ b)|eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ b)];eqs].
Qed.
Definition resolve G Q F W A n j u C E i T x h V (m:derives G(ArithmeticTypingOffsetSetup.conditions F))(inc:derives G(ArithmeticTypedSourceTransfer.includes Q(target F W A)))
 (room:derives G(Le n(O.amount F)))(map0:derives G(mapped Q F n j u C E))(below:derives G(Le(Succ i)j))(lk:derives G(get Q C i T))(op:derives G(row Q n j u T x h V)):
 derives G(get (target F W A) E i V).
Proof.
 pose (last:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ inc op).
 eapply ArithmeticFusedSymbolicDeclarationPackage.open0;[exact (at_index _ _ _ _ _ _ _ _ _ _ map0 below lk)|];intros J f p move pt;rewrite fact_rename.
 pose proof(move _ m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm. pose proof(move _ last) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 pose (loc:=and_left _ _ _ pt). pose (d:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ loc))).
 pose (eq0:=ArithmeticFusedSymbolicDeclarationOrigin.read J (O.rename_parameters f F)p(p 7)(rn f n)(rn f j)(rn f u)(rn f T)(p 8)(rn f x)(rn f h)(rn f V)mm (transitive _ _ _ _ d (move _ room))loc rr).
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ pt)];eqs.
Qed.
End ArithmeticFusedSymbolicDeclarationMap.
Print Assumptions ArithmeticFusedSymbolicDeclarationMap.resolve.
