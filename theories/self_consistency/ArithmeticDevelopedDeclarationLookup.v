(** A newer variable has a computable substituted classifier at the reached
    cutoff. The target lookup determines its normal value even when the
    source occurrence, for instance an intermediate operator, has no read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicDeclarationPackage
 ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedDeclarationLift ArithmeticFusedPathDeclaration ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicSiteGraph ArithmeticParallelPassObservation ArithmeticTypedSourceLeafPackets ArithmeticTermTowerBounds ArithmeticProjectedBinderBudget.
Module ArithmeticDevelopedDeclarationLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation get Q E i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[E;i;T]).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition output G F n k u T D i Z:=forall J f raw script V,mv G J f->
 derives J(row(dst(O.rename_parameters f F))(rn f n)(rn f k)(rn f u)(rn f T)raw script V)->
 derives J(get(dst(O.rename_parameters f F))(rn f D)(rn f i)V)->derives J(rename_formula f Z).
Definition from_map G Q F n k u C D i T Z
 (m:derives G(ArithmeticTypingOffsetSetup.conditions F))(room:derives G(Le n(O.amount F)))
 (tracked:derives G(ArithmeticFusedSymbolicDeclarationMap.mapped Q F n k u C D))
 (before:derives G(Le(Succ i)k))(lookup:derives G(get Q C i T))(go:output G F n k u T D i Z):derives G Z.
Proof.
 eapply ArithmeticFusedSymbolicDeclarationPackage.open0;[exact(ArithmeticFusedSymbolicDeclarationMap.at_index _ _ _ _ _ _ _ _ _ _ tracked before lookup)|].
 intros J f p move pt. pose proof(move _ m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose(loc:=and_left _ _ _ pt). pose(d:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ loc))).
 eapply(ArithmeticDevelopedDeclarationLift.placed _ _ _ _ _ _ _ _ _ _ mm (transitive _ _ _ _ d (move _ room))loc).
 intros K g raw script more entry;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticDevelopedDeclarationLift.composed in entry. repeat rewrite rename_term_comp in entry.
 pose proof(more _ (and_right _ _ _ pt)) as found;rewrite ArithmeticCheckerFacts.fact_rename in found.
 eapply(go K (fun z=>g(f z))raw script(rn g(p 8))(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more));
 [exact entry|].
 change (derives K(get(dst(O.rename_parameters g(O.rename_parameters f F)))(rn g(rn f D))(rn g(rn f i))(rn g(p 8)))) in found.
 rewrite ArithmeticDevelopedDeclarationLift.composed,!rename_term_comp in found;exact found.
Qed.
Theorem at_path G Q F W A budget r p q root D0 s D i T Z
 (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)D0(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (hit:derives G(path Q p q(vertex root D0)s D))
 (formed:derives G(ArithmeticTypedSourceLeafPackets.wf(dst F)(s 0)D))(limit:derives G(Le(s 0)(normal_bound Q)))
 (before:derives G(Le(Succ i)(s 2)))(lookup:derives G(get Q(s 1)i T))(go:output G F(s 0)(s 2)(s 3)T D i Z):derives G Z.
Proof.
 pose(guard:=ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 eapply(from_map G Q F(s 0)(s 2)(s 3)(s 1)D i T Z (and_left _ _ _ alloc));[|exact(imp_elim _ _ _ guard formed)|exact before|exact lookup|exact go].
 eapply transitive;[exact limit|eapply transitive;[field ready|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field alloc]]].
Qed.
End ArithmeticDevelopedDeclarationLookup.
Print Assumptions ArithmeticDevelopedDeclarationLookup.at_path.
