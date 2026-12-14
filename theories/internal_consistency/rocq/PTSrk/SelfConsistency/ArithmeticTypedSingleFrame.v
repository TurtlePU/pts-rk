(** The genuine source judgments and small identity used by single substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticIdentityReplaceSetup
 ArithmeticIdentityReplaceSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftSetup
 ArithmeticTypedLiftConstruction ArithmeticTypedInsertion ArithmeticTypedSingleSetup ArithmeticTypedSingleOperations
 ArithmeticTypedSingleRoot ArithmeticWorkerConstructionSyntax ArithmeticHereditaryProgram ArithmeticArgumentPruning.
Module ArithmeticTypedSingleFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Definition frame H r n D A u a av E:=And (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)) (And (ArithmeticHereditaryNormalSyntax.normal (source H) n A) (And (ArithmeticTypedEnvironmentSyntax.typing (source H) n D u A) (And (ArithmeticHereditaryNormalSyntax.normal (source H) n u) (And (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]) (And (Le av r) (And (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) (And (ArithmeticIdentityReplaceSyntax.identity (identity H) n E) (Eq Zero Zero)))))))).
Lemma frame_rename H r n D A u a av E f : rename_formula f (frame H r n D A u a av E)=
 frame (rename_parameters f H) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f A)
 (rename_term f u) (rename_term f a) (rename_term f av) (rename_term f E).
Proof. unfold frame;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,
 fact_rename,ArithmeticIdentityReplaceSyntax.identity_rename;cbn [rename_term];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition type_typing G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)).
Proof. eapply and_left;exact HF. Defined.
Definition type_normal G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n A).
Proof. eapply and_left;eapply and_right;exact HF. Defined.
Definition value_typing G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D u A).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HF. Defined.
Definition value_normal G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition rank_numeral G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition rank_bound G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (Le av r).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition worker_rank_bound G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition identity_value G H r n D A u a av E (HF:derives G (frame H r n D A u a av E)) : derives G (ArithmeticIdentityReplaceSyntax.identity (identity H) n E).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition normal_bound G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (Le n (ArithmeticIdentityReplaceSetup.normal_bound (identity H))).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)
 [n;A] 0 (type_normal G H r n D A u a av E HF))|exact (source_normal_cover G H HM)]. Defined.
Definition root_scope G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (And (fact (ArithmeticHereditaryNormalSetup.worker_table (worker_source H)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H)))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;binary GExtend E u])
 (And (fact (ArithmeticHereditaryNormalSetup.worker_table (worker_source H)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H)))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;Succ n;binary GExtend E u])
 (ArithmeticWorkerConstructionSyntax.rooted (worker H) n (binary GExtend E u)))).
Proof. exact (ArithmeticTypedSingleRoot.construct G (worker H) (identity H) n E u
 (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) (models G H HM)) (identity_model G H HM)
 (identity_syntax_cover G H HM) (single_cover G H HM)
 (normal_bound G H r n D A u a av E HM HF) (identity_value G H r n D A u a av E HF)
 (ArithmeticTypedSingleOperations.source_scope G H n D u A HM (value_typing G H r n D A u a av E HF))). Defined.
Definition root G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (ArithmeticWorkerConstructionSyntax.rooted (worker H) n (binary GExtend E u)).
Proof. eapply and_right;eapply and_right;exact (root_scope G H r n D A u a av E HM HF). Defined.
Definition insertion G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (ArithmeticTypedInsertion.extension (source_transport H) n D A).
Proof. exact (ArithmeticTypedLiftConstruction.source_insert G (lift_setup H) n D A a av (models G H HM)
 (type_typing G H r n D A u a av E HF) (type_normal G H r n D A u a av E HF) (rank_numeral G H r n D A u a av E HF)). Defined.
End ArithmeticTypedSingleFrame.
Print Assumptions ArithmeticTypedSingleFrame.root_scope.
Print Assumptions ArithmeticTypedSingleFrame.insertion.
