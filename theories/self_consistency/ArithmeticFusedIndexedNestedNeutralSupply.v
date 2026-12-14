(** A physical application supplies its dependent readback for arbitrary
    small tables chosen later by the marked path proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticWorkerConstructionSetup
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureTypedBinder ArithmeticFusedZeroModelChoice ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroApplicationClosure
 ArithmeticFusedZeroTypedApplication ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier ArithmeticElementaryNaturalityResult
 ArithmeticFusedIndexedNestedNeutralRead ArithmeticFusedIndexedApplicationRead ArithmeticTypingOffsetSetup ArithmeticFusedFutureWindow.
Module ArithmeticFusedIndexedNestedNeutralSupply.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module F:=ArithmeticFusedIndexedNestedNeutralRead.ArithmeticFusedIndexedNestedNeutralRead.
Module R:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.
Module X:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module N:=ArithmeticElementaryNaturalityResult.ArithmeticElementaryNaturalityResult.
Local Abbreviation rn:=rename_term. Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cap:=ArithmeticFusedZeroApplicationClosure.capacity.
Local Abbreviation rd:=ArithmeticFusedZeroTypedApplication.read. Local Abbreviation rr s v:=(replaced (K s) (Succ Zero) (depth v) (env v)).
Local Abbreviation nf:=ArithmeticFusedFutureFamilyBinder.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition cost s:=cap (R.model (X.carrier s)).
Lemma cost_ren s f:rn f (cost s)=cost (move_setup f s).
Proof. unfold cost;rewrite ArithmeticFusedZeroApplicationClosure.capacity_rename,R.model_ren,X.carrier_ren;reflexivity. Qed.
(** The first fifteen entries are the original typing rule assignment. Entries
    15 through 19 are the selected domain, lift, codomain, argument, and type. *)
Definition data s v (a p:nat->term):=
 And (conditions (ArithmeticFusedFutureBinderReturn.worker s v a))
 (And (ArithmeticFusedFutureTypedBinder.shifted_for true s v (p 4) (p 15) a (p 16))
 (And (typing (origin s) (arity v) (domain v) (p 2) (pi (p 4) (p 5)))
 (And (typing (origin s) (arity v) (domain v) (p 3) (p 4))
 (And (typing (origin s) (Succ (arity v)) (ext (domain v) (p 4)) (p 5) (sort (p 11)))
 (And (nf s (arity v) (app (p 2) (p 3)))
 (And (rd (origin s) (arity v) (p 3) (p 7) (p 8))
 (And (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Substitute [Zero;p 8;p 5;p 14])
 (And (rd (origin s) (arity v) (p 14) (p 13) (p 6))
 (And (rr s v (pi (p 4) (p 5)) (pi (p 15) (p 17)))
 (And (rr s v (p 3) (p 18)) (rr s v (p 6) (p 19)))))))))))).
Definition act f (p:nat->term) i:=rn f (p i).
Lemma data_ren s v a p f:rename_formula f (data s v a p)=data (move_setup f s) (move_frame f v) (act f a) (act f p).
Proof.
 unfold data,act,rd,nf;cbn [rename_formula];rewrite conditions_rename,ArithmeticFusedFutureTypedBinder.worker_ren,
 (ArithmeticFusedFutureTypedBinder.shifted_ren_for true),!typing_rename,!fact_rename,!ArithmeticNormalizedFacts.fact_rename,!replaced_rename.
 cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 unfold ArithmeticFusedFutureBinderChoice.source;rewrite ?ArithmeticFusedFutureSourceReserve.bound_ren;reflexivity.
Qed.
Definition provide G s v w z a p size raw normal
 (ready:C.ready G s v w z) (req:derives G (data s v a p)) (fits:derives G (Le (cost s) size))
 (sm:derives G (model size raw (Succ size))) (nm:derives G (ArithmeticNormalizedFacts.model size raw (Succ size) normal (Succ size))):
 derives G (N.result size raw size normal (depth v) (p 18) (p 17) (p 19)).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (R.terminal (X.carrier s))).
 intros H f mv rt nt wt it chosen bounds. rewrite N.result_rename.
 pose proof (mv _ req) as vals;rewrite data_ren in vals.
 pose proof (mv _ sm) as mr;rewrite model_rename in mr.
 pose proof (mv _ nm) as mn;rewrite ArithmeticNormalizedFacts.model_rename in mn.
 pose proof (mv _ fits) as budget;cbn [rename_formula] in budget;rewrite cost_ren in budget.
 rewrite R.terminal_ren,X.carrier_ren in chosen.
 pose (s':=move_setup f s);pose (v':=move_frame f v);pose (p':=act f p).
 eapply (F.at_tables H s' v' (rn f w) (rn f z) (C.transport G H f s v w z mv ready) (act f a) rt nt wt it
 (p' 4)(p' 5)(p' 2)(p' 3)(p' 6)(p' 14)(p' 13)(p' 7)(p' 8)(p' 11)(p' 15)(p' 16)(p' 17)(p' 18)(p' 19)).
 all: first [solve [apply ArithmeticTypedModelSyntax.ready,chosen]|idtac].
 all: first [field vals|exact mr|exact mn|exact budget].
Defined.
Definition physical G s v w z a p (ready:C.ready G s v w z) (req:derives G (data s v a p)):
 derives G (ArithmeticFusedIndexedApplicationRead.computed (target s) (depth v) (p 18) (p 17) (p 19)).
Proof.
 pose (mq:=ArithmeticFusedFutureWindow.prefix G s v (C.facts ready C.Started)).
 eapply (provide G s v w z a p);[exact ready|exact req|apply (ArithmeticFusedIndexedApplicationRead.funding G s Zero Zero Zero Zero)|
 exact (ArithmeticTypingOffsetSetup.source_original _ _ mq)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mq)].
Defined.
End ArithmeticFusedIndexedNestedNeutralSupply.
Print Assumptions ArithmeticFusedIndexedNestedNeutralSupply.provide.
Print Assumptions ArithmeticFusedIndexedNestedNeutralSupply.physical.
