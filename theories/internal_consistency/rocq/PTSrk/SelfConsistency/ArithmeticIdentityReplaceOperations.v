(** Discharged capacities and concrete identity operations used by the
    source-code induction. Only model and elementary carrier premises remain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax
  ArithmeticIdentityWorkerBounds ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticElementaryIdentityExport
  ArithmeticIdentityLookupConstruction ArithmeticIdentityLiftConstruction.
Module ArithmeticIdentityReplaceOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax.
Definition normal_length G q P n t (HN:derives G (normal q P n t)) : derives G (Le n (normal_bound P)).
Proof. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (normal_op q)) [n;t] 0 HN). Defined.
Definition normal_code G q P n t (HN:derives G (normal q P n t)) : derives G (Le t (normal_bound P)).
Proof. apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (normal_op q)) [n;t] 1 HN). Defined.
Definition identity_code G P n E (HI:derives G (identity P n E)) : derives G (Le E (syntax_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (syntax_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;E] 1 HI). Defined.
Definition worker_inclusion G P (HM:derives G (conditions P)) : derives G (Le (syntax_bound P) (ArithmeticIdentityReplaceSetup.worker_bound P)).
Proof. eapply transitive;[apply ArithmeticIdentityWorkerBounds.carrier|exact (worker_capacity G P HM)]. Defined.
Definition source_fact G P op xs (HM:derives G (conditions P))
  (HF:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (syntax_bound P)) op xs)) :
  derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (ArithmeticIdentityReplaceSetup.worker_bound P)) op xs).
Proof.
  eapply ArithmeticHereditaryCarrier.two_model_fact;
    [exact (worker_inclusion G P HM)|apply reflexive|exact (original_model G P HM)|exact (original_model G P HM)|exact (source_model G P HM)|exact (worker_model G P HM)|exact HF].
Defined.
Definition scoped_identity G P n E (HM:derives G (conditions P)) (HN:derives G (Le n (normal_bound P)))
  (HI:derives G (identity P n E)) :
  derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (syntax_bound P)) ArithmeticHereditaryProgram.EnvScope [n;n;E]).
Proof. eapply ArithmeticElementaryIdentityExport.identity_scope;
  [exact (original_model G P HM)|exact (source_model G P HM)|exact (identity_capacity G P HM)|exact (identity_capacity G P HM)|exact HN|exact HI]. Defined.
Definition lookup G P n E i a (HM:derives G (conditions P)) (HB:derives G (Le n (normal_bound P)))
  (HI:derives G (identity P n E))
  (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
  (HK:derives G (Le (Succ i) n)) :
  derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (ArithmeticIdentityReplaceSetup.worker_bound P)) ArithmeticHereditaryProgram.EnvGet [E;i;unary TVar a]).
Proof.
  eapply ArithmeticIdentityLookupConstruction.get;
    [exact (original_model G P HM)|exact (source_model G P HM)|exact (worker_model G P HM)|exact (entry_model G P HM)|exact (worker_inclusion G P HM)| |exact (entry_capacity G P HM)| |exact HI|exact (scoped_identity G P n E HM HB HI)|exact HN|exact HK].
  - eapply transitive;[apply ArithmeticIdentityWorkerBounds.lookup_capacity|exact (worker_capacity G P HM)].
  - eapply transitive;[apply ArithmeticIdentityWorkerBounds.zero_capacity|exact (identity_capacity G P HM)].
Defined.
Definition lift G P n E (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (normal_bound P)))
  (HI:derives G (identity P n E)) : derives G (ArithmeticIdentityLiftConstruction.certificate (syntax_bound P) (source_table P) n E).
Proof. eapply ArithmeticIdentityLiftConstruction.lift;
  [exact (original_model G P HM)|exact (source_model G P HM)|exact (identity_capacity G P HM)|exact HN|exact HI]. Defined.
Definition replace_head G q P r n E t (HM:derives G (conditions P))
  (HR:derives G (Le r (syntax_bound P))) (HN:derives G (normal q P n t)) (HI:derives G (identity P n E)) :
  derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;t]) (ArithmeticIdentityReplaceSetup.worker_bound P)).
Proof.
  eapply transitive;[apply ArithmeticIdentityWorkerBounds.five|exact (worker_capacity G P HM)].
  - exact HR.
  - eapply transitive;[exact (normal_length G q P n t HN)|exact (normal_source_bound G P HM)].
  - exact (identity_code G P n E HI).
  - eapply transitive;[exact (normal_code G q P n t HN)|exact (normal_source_bound G P HM)].
  - eapply transitive;[exact (normal_code G q P n t HN)|exact (normal_source_bound G P HM)].
Defined.
End ArithmeticIdentityReplaceOperations.
Print Assumptions ArithmeticIdentityReplaceOperations.lookup.
Print Assumptions ArithmeticIdentityReplaceOperations.lift.
