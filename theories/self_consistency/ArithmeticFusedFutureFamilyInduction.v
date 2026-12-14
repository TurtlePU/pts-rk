(** The future-frame instance of ORIGINAL least-typing induction.
    Readiness records constructed observers and explicit numerical guards.
    Leaves and all non-typing rules are proved; the three structural clauses
    remain the explicit gate, rather than a hidden totality assumption. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingLeafSteps
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedZeroSelection ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureFrameFamily
 ArithmeticFusedFutureFamilyActions ArithmeticFusedFutureFamilyInstance.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticEquality ArithmeticDomainDeductions ArithmeticTypedFamilyInvariant
 ArithmeticTypedFamilyClosure ArithmeticFusedFutureFamilyLeaves ArithmeticFusedFutureFamilyInvariant ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticCallSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax ArithmeticHornProofs ArithmeticFusedTypingClosure.
Module ArithmeticFusedFutureFamilyInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term.
Local Abbreviation schema:=ArithmeticFusedFutureFamilyInvariant.schema.
Local Abbreviation origin:=ArithmeticFusedFutureFrameFamily.origin.
Local Abbreviation ren:=ArithmeticFusedFutureFrameFamily.ren.
Local Abbreviation lift:=ArithmeticFusedFutureFrameFamily.lift.
Local Abbreviation spec:=ArithmeticFusedFutureFrameFamily.spec.
Local Abbreviation family:=ArithmeticFusedFutureFamilyInstance.family.
Local Abbreviation move_setup:=ArithmeticFusedFutureFrameEntries.move_setup.
Local Abbreviation width:=ArithmeticFusedFutureFrameEntries.width.
Local Abbreviation bound:=ArithmeticFusedFutureFrameEntries.bound.
Local Abbreviation duration:=ArithmeticFusedFutureFrameEntries.duration.
Local Abbreviation price:=ArithmeticFusedFutureFrameEntries.price.
Inductive ready (G:list formula):ArithmeticFusedFutureFrameFamily.family->Type:=
| Ready s k0 n0 w e Z
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (ArithmeticFusedFutureFrameEntries.origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (ArithmeticFusedFutureFrameEntries.maps s)
  (ArithmeticFusedFutureFrameEntries.worker s) (width s) (duration s)))
 (common:derives G (ArithmeticFusedFutureFamilyInstance.common s k0 n0))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (ArithmeticFusedFutureFrameEntries.classifier s)) w))
 (paid:derives G (Le (ArithmeticFusedEnvironmentWidth.limit (bound s)) (price s))):
 ready G (family s k0 n0 w e Z).
Definition transport G J f (move:forall X,derives G X->derives J (rename_formula f X)) F (M:ready G F):ready J (ren f F).
Proof.
 destruct M as [s k0 n0 w e Z hw hm mo fund common small paid].
 rewrite ArithmeticFusedFutureFamilyInstance.family_ren;eapply Ready.
 - change (rn f (width s)=ArithmeticFusedFutureLiftedBudget.width (rn f w) (rn f (duration s))).
   rewrite hw,ArithmeticFusedFutureLiftedBudget.width_ren;reflexivity.
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite hm,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - pose proof (move _ mo) as h;rewrite conditions_rename in h;exact h.
 - pose proof (move _ fund) as h;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in h;exact h.
 - pose proof (move _ common) as h;rewrite ArithmeticFusedFutureFamilyInstance.common_ren in h;exact h.
 - pose proof (move _ small) as h;cbn [rename_formula] in h;
   rewrite ArithmeticFusedFutureFamilyLeaves.floor_ren,ArithmeticFusedFutureFrameEntries.class_ren in h;exact h.
 - pose proof (move _ paid) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in h;exact h.
Defined.
Definition renamed G F f (M:ready G F):ready (map (rename_formula f) G) (ren f F).
Proof. eapply transport;[intros X h;apply renaming;exact h|exact M]. Defined.
Definition pushed n V G F (M:ready G F):ready (context n V G) (lift n F).
Proof. eapply transport;[intros X h;exact (push n V G _ h)|exact M]. Defined.
Definition moved G J F (inc:incl G J) (M:ready G F):ready J F.
Proof.
 destruct M as [s k0 n0 w e Z hw hm mo fund common small paid].
 eapply (Ready J s k0 n0 w e Z);[exact hw|exact hm| | | | | ].
 all: eapply weaken;[exact inc|eassumption].
Defined.
Definition model G F (M:ready G F):derives G (conditions (origin F)).
Proof. destruct M;assumption. Defined.
Definition leaf_spec G F k C kind code A (M:ready G F)
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A)):
 derives G (spec F k C (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof. destruct M;eapply ArithmeticFusedFutureFamilyLeaves.leaf;eassumption. Defined.
Definition actual:=ArithmeticTypedFamilyClosure.actual schema.
Definition head:=ArithmeticTypedFamilyClosure.head schema.
Definition other_branch:=ArithmeticTypedFamilyClosure.other_branch schema.
Local Ltac extend_ready H:=refine (moved _ _ _ _ H);intros X HX;cbn [map In] in *;tauto.
Definition leaf_branch G F T x c kind k C code A
 (shape:ArithmeticHornProofs.head (body c)=query Typing [k;C;unary (ArithmeticTypingLeafSteps.tag kind) code;A])
 (M:ready G F) (old:derives G (actual F x)):
 branch c G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T
  (Succ (normal_bound (origin F))) x (inst x (ArithmeticFusedFutureFamilyInvariant.property F)).
Proof.
 pose proof (pushed (local_count (body c)) (normal_bound (origin F)) G F M) as PM.
 pose proof (head G F T x c old) as typed;rewrite shape in typed.
 unfold branch,raise;rewrite renamed_instance,ArithmeticFusedFutureFamilyInvariant.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite ArithmeticFusedFutureFamilyInvariant.property_inst,shape.
 apply ArithmeticFusedFutureFamilyInvariant.introduce;eapply leaf_spec;[extend_ready PM|exact typed].
Defined.
Definition sort_branch G F T x M old:=leaf_branch G F T x typing_sort false
 (Var 0) (Var 1) (Var 2) (unary TSort (nc 0)) eq_refl M old.
Definition variable_branch G F T x M old:=leaf_branch G F T x typing_variable true
 (Var 0) (Var 1) (Var 2) (Var 4) eq_refl M old.
Definition simple_branches G F T x (M:ready G F) (old:derives G (actual F x)):
 branches ArithmeticFusedTypingClosure.simple G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T
 (Succ (normal_bound (origin F))) x (inst x (ArithmeticFusedFutureFamilyInvariant.property F)).
Proof.
 unfold ArithmeticFusedTypingClosure.simple,ArithmeticFusedTypingClosure.prefix,ArithmeticFusedTypingClosure.suffix,
  program,all_operations,selected;cbn [map concat List.app firstn skipn].
 repeat (split;[first [eapply other_branch;[reflexivity|discriminate]|
  exact (sort_branch G F T x M old)|exact (variable_branch G F T x M old)]|]);exact tt.
Defined.
Definition leaf_instance:ArithmeticTypedFamilyClosure.leaf_instance schema:=
 ArithmeticTypedFamilyClosure.LeafInstance schema ready renamed moved model simple_branches.
Definition gate:=ArithmeticTypedFamilyClosure.gate schema.
Definition from_critical:=ArithmeticTypedFamilyClosure.from_critical schema.
Definition candidate_closed:=ArithmeticTypedFamilyClosure.candidate_closed schema leaf_instance.
Definition preservation:=ArithmeticTypedFamilyClosure.preservation schema leaf_instance.
Definition typed_spec:=ArithmeticTypedFamilyClosure.typed_spec schema.
Definition at_typing:=ArithmeticTypedFamilyClosure.at_typing schema leaf_instance.
End ArithmeticFusedFutureFamilyInduction.
Print Assumptions ArithmeticFusedFutureFamilyInduction.simple_branches.
Print Assumptions ArithmeticFusedFutureFamilyInduction.at_typing.
