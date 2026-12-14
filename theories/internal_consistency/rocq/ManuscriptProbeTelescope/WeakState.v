(** Context information preserved below a binder. A single raw receiver
    stores the original lookup, the serialized type context and its scope
    evidence. The six-rule receiver holds the grade lookup and telescope. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticScopeCarrier ArithmeticSerializationSyntax ArithmeticSerializationBounds ArithmeticSerializationStructural
 ArithmeticHornModelSubstitution ArithmeticTermTowerBounds ArithmeticRawExponentBudget ArithmeticPairEnvelope
 ArithmeticFusedFutureInsertionEnvelope ArithmeticNaturalTotality ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticSubstitutionComposition ArithmeticDomainSyntax.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require ContextSize LookupMap.
From ManuscriptProbeDepth Require DepthRoom DomainScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Definition env:=nat->term.
Definition act (f:nat->nat)(e:env) i:=rn f (e i).
Definition sub (s:nat->term)(e:env)i:=st s (e i).
Definition service (p:env):=DepthRoom.params (p 0)(p 1)(p 3)(p 2)(p 4)(p 5)(p 6)(p 7).
Definition scope_model (p:env):=And(model (p 8)(p 9)(Succ(p 8)))
 (And(Le(p 3)(p 8))(And(Le(ArithmeticScopeCarrier.scope_limit(p 0))(p 8))
 (Le(ArithmeticSerializationBounds.limit(p 8))(p 6)))).
Definition limits (p:env):=And(Le(Succ(p 0))(p 10))(And(Le(p 3)(p 10))
 (And(Le(ContextSize.ceiling(p 0))(p 10))(And(Le(ArithmeticSerializationBounds.limit(p 10))(p 6))
 (And(Le(Workspace.price(p 10))(p 6))(Le(Workspace.price(p 10))(p 4)))))).
Definition resources (p:env):=And(DepthRoom.setup(service p))(And(scope_model p)(limits p)).
Lemma setup_sub p s:subst_formula s(resources p)=resources(sub s p).
Proof.
 unfold resources,scope_model,limits;cbn [subst_formula].
 rewrite <- (DepthRoom.setup_sub (service p)),ArithmeticSubstitutionComposition.formula_comp,DepthRoom.setup_sub.
 rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticScopeCarrier.scope_limit_subst,
 !ArithmeticSerializationBounds.limit_subst. unfold ContextSize.ceiling,ContextSize.seed,Workspace.price;
 cbn [st];rewrite ArithmeticRawExponentBudget.exponent_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma setup_ren e f:rename_formula f(resources e)=resources(act f e).
Proof. change (rename_formula f (resources(sub e Var))=resources(act f e)); rewrite <-(setup_sub Var e),ArithmeticFormulaActions.rename_subst_formula,setup_sub;reflexivity. Qed.
Definition context (e:env) n D E F L:=And (ContextSize.pair (e 0)n F L)
 (And (VariablePremises.wf (e 4)(e 5)(Succ n)F L)
 (And (ArithmeticSerializationSyntax.certificate (e 6)(e 7) F)
 (And (LookupMap.carries Lookup (e 3)(e 2)(e 6)(e 7) D F)
      (LookupMap.carries Maximum (e 0)(e 1)(e 4)(e 5) E L)))).
Lemma carries_sub op V H X K C D s:subst_formula s (LookupMap.carries op V H X K C D)=
 LookupMap.carries op (st s V)(st s H)(st s X)(st s K)(st s C)(st s D).
Proof. unfold LookupMap.carries;rewrite ArithmeticUniversalBlocks.block_subst,LookupMap.point_sub,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma context_sub e n D E F L s:subst_formula s(context e n D E F L)=
 context(sub s e)(st s n)(st s D)(st s E)(st s F)(st s L).
Proof. unfold context,ContextSize.pair,VariablePremises.wf;cbn [subst_formula];rewrite
 !ArithmeticFusedFutureInsertionEnvelope.band_sub,ArithmeticSerializationSyntax.certificate_subst,
 fact_subst,!carries_sub;reflexivity. Qed.
Lemma context_ren e n D E F L f:rename_formula f(context e n D E F L)=
 context(act f e)(rn f n)(rn f D)(rn f E)(rn f F)(rn f L).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,context_sub;unfold context,sub,act;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma small e n D E F L:bounded(context e n D E F L).
Proof. unfold context,ContextSize.pair,ArithmeticFusedFutureInsertionEnvelope.band,ArithmeticRawExponentBudget.result,
 ArithmeticPairEnvelope.envelope;repeat first[apply fact_bounded|apply LookupMap.bounded|
 apply ArithmeticSerializationSyntax.certificate_bounded|apply bounded_and|constructor]. Qed.
Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
