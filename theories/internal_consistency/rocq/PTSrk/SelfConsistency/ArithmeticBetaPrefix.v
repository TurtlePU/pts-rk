(** Construct a literal one-step head beta prefix from original scopes and substitution. The discarded descriptor shapes are constructed from the existing finite program; no readback acceptance or normalization is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornInstanceSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedConstruction ArithmeticWeakReadbackConstructors ArithmeticHeadPathProgram.
Module ArithmeticBetaPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Definition filler:=unary CVar (atom TSort).
Definition marker:=binary SContract filler filler.
Definition redex a b u:=binary TApp (binary TLam a b) u.
Lemma filler_rename f : rename_term f filler=filler.
Proof. reflexivity. Qed.
Lemma filler_subst f : subst_term f filler=filler.
Proof. reflexivity. Qed.
Lemma marker_rename f : rename_term f marker=marker.
Proof. reflexivity. Qed.
Lemma marker_subst f : subst_term f marker=marker.
Proof. reflexivity. Qed.
Lemma redex_rename a b u f : rename_term f (redex a b u)=redex (rename_term f a) (rename_term f b) (rename_term f u).
Proof. unfold redex;rewrite !binary_rename;reflexivity. Qed.
Lemma redex_subst a b u f : subst_term f (redex a b u)=redex (subst_term f a) (subst_term f b) (subst_term f u).
Proof. reflexivity. Qed.
Definition atomic_shape G V R m T (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (HC:derives G (Le (query AShape [atom TSort]) V)) : derives G (ArithmeticNormalizedFacts.fact T (Succ V) AShape [atom TSort]).
Proof.
 eapply (ArithmeticNormalizedConstruction.instance G a_sort 3 V R m T (fun _=>Zero) AShape [atom TSort]);
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HC].
 intros i Hi;cbn in Hi;exfalso;lia.
Defined.
Definition shape G V R m T (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CA:derives G (Le (query AShape [atom TSort]) V)) (CN:derives G (Le (query NShape [filler]) V)) :
 derives G (ArithmeticNormalizedFacts.fact T (Succ V) NShape [filler]).
Proof.
 pose proof (atomic_shape G V R m T HM CA) as HA.
 eapply (ArithmeticNormalizedConstruction.instance G n_atomic 0 V R m T (fun _=>atom TSort) NShape [filler]);
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact CN].
 - intros i Hi;apply reflects;exact (field_bound G T (Succ V) (slot AShape) [atom TSort] 0 HA).
 - change (derives G (And (inst (query AShape [atom TSort]) (ArithmeticHornInstanceSyntax.predicate T (Succ V))) (Eq Zero Zero))).
   rewrite ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact HA|apply eq_reflexivity].
Defined.
Definition weak G V R m T n a b u v (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CA:derives G (Le (query AShape [atom TSort]) V)) (CN:derives G (Le (query NShape [filler]) V))
 (HA:derives G (fact R m Scope [n;a])) (HB:derives G (fact R m Scope [Succ n;b]))
 (HU:derives G (fact R m Scope [n;u])) (HS:derives G (fact R m Substitute [Zero;u;b;v]))
 (HV:derives G (fact R m Scope [n;v]))
 (CW:derives G (Le (query WeakTarget [n;redex a b u;marker;v]) V)) :
 derives G (fact T (Succ V) (slot WeakTarget) [n;redex a b u;marker;v]).
Proof. pose proof (shape G V R m T HM CA CN) as HF.
 exact (ArithmeticWeakReadbackConstructors.beta G V R m T n a b u filler filler v HM HF HF HA HB HU HS HV CW). Defined.
Definition head G V R m T W H n a b u v
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MH:derives G (ArithmeticHeadPathProgram.model W T (Succ V) H))
 (CV:derives G (Le V W))
 (CA:derives G (Le (query AShape [atom TSort]) V)) (CN:derives G (Le (query NShape [filler]) V))
 (HA:derives G (fact R m Scope [n;a])) (HB:derives G (fact R m Scope [Succ n;b]))
 (HU:derives G (fact R m Scope [n;u])) (HS:derives G (fact R m Substitute [Zero;u;b;v]))
 (HV:derives G (fact R m Scope [n;v]))
 (CW:derives G (Le (query WeakTarget [n;redex a b u;marker;v]) V))
 (CZ:derives G (Le (ArithmeticHeadPathProgram.query n v Zero v) W))
 (CH:derives G (Le (ArithmeticHeadPathProgram.query n (redex a b u) (Succ Zero) v) W)) :
 derives G (ArithmeticHeadPathProgram.fact W H n (redex a b u) (Succ Zero) v).
Proof.
 pose proof (weak G V R m T n a b u v MN CA CN HA HB HU HS HV CW) as HW.
 eapply (ArithmeticHeadPathProgram.step G W T (Succ V) H n (redex a b u) Zero v marker v);
 [exact MH|exact (ArithmeticHeadPathProgram.identity G W T (Succ V) H n v MH CZ)|exact HW| | |exact CH].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;redex a b u;marker;v] 2 HW)|exact CV].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;redex a b u;marker;v] 3 HW)|exact CV].
Defined.

End ArithmeticBetaPrefix.
