(** Assemble the retained-world declaration from a computed domain, the
    actual extended-context scope, and the already funded low readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticNormalizedProgram ArithmeticHereditaryFunctionSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality
 ArithmeticFusedBinderAssembly ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalProducts ArithmeticWorkerConstructionSetup
 ArithmeticTypingOffsetParameters ArithmeticFusedFutureLiftedReplay ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureObserverChoice ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticQuoteOutputSyntax ArithmeticQuoteEnvelopes
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedFutureGuardedBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation strong s v:=(ArithmeticFusedFutureGuardedResult.point (local s v) (worlds s v)).
Local Abbreviation allowance s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation sort g:=(unary TSort g).
Local Abbreviation srcb:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation srct:=ArithmeticTypingOffsetParameters.src_aux.
Local Abbreviation ctx s n D:=(fact (ArithmeticTypingOffsetParameters.scope_table (target s))
 (Succ (ArithmeticTypingOffsetParameters.scope_bound (target s))) Context [n;D]).
Local Abbreviation read s n u q:=(fact (srct (target s)) (Succ (srcb (target s)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;q;u]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition parameters s v:=ArithmeticFusedFutureModalWorld.Retained (worlds s v).
Definition declaration s v u g gi q:=ArithmeticFusedFutureModalProducts.domain (parameters s v) (depth v) (context v) u g gi q.
Lemma parameters_ren s v f:ArithmeticFusedFutureModalWorld.ren f (parameters s v)=parameters (move_setup f s) (move_frame f v).
Proof. unfold parameters;change (ArithmeticFusedFutureModalWorld.ren f (ArithmeticFusedFutureModalWorld.Retained (worlds s v))) with
 (ArithmeticFusedFutureModalWorld.Retained (ArithmeticFusedFutureGuardedWorld.ren f (worlds s v)));
 rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity. Qed.
Lemma declaration_ren s v u g gi q f:rename_formula f (declaration s v u g gi q)=declaration (move_setup f s) (move_frame f v)
 (rename_term f u) (rename_term f g) (rename_term f gi) (rename_term f q).
Proof. unfold declaration;rewrite ArithmeticFusedFutureModalProducts.domain_ren,parameters_ren;reflexivity. Qed.
Lemma strong_ren s v t A u V f:rename_formula f (strong s v t A u V)=strong (move_setup f s) (move_frame f v)
 (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. rewrite ArithmeticFusedFutureGuardedResult.point_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity. Qed.
Definition functional G s v (h:derives G (start s v)):
 derives G (ArithmeticHereditaryFunctionSetup.conditions (ArithmeticFusedBinderAssembly.worker (K s))).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 apply ArithmeticFusedBinderAssembly.functional;field (and_left _ _ _ rr).
Defined.
Definition sorted G s v t g u V (h:derives G (start s v)) (r:derives G (strong s v t (sort g) u V)):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) u (sort g)).
Proof.
 eapply (ArithmeticFusedFutureGuardedLeaves.values _ _ _ _ u V);[apply eq_reflexivity| |field r].
 apply symmetry;eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
  (Succ Zero) (depth v) (env v) g V);
 [exact (functional _ _ _ h)|field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ r))))].
Defined.
Definition aligned G s v t A a u V Y Z (h:derives G (start s v))
 (r:derives G (strong s v t A u V)) (c:derives G (strong s v A a Y Z)):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) u Y).
Proof.
 eapply (ArithmeticFusedFutureGuardedLeaves.values _ _ _ _ u V);[apply eq_reflexivity| |field r].
 eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker (K s))
  (Succ Zero) (depth v) (env v) A V Y);
 [exact (functional _ _ _ h)|field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ r))))|
 field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ c)))].
Defined.
Definition worker_room G s:derives G (Le (worker_bound (K s)) (srcb (target s))).
Proof.
 change (derives G (Le (worker_bound (K s)) (ArithmeticFusedFutureObserverChoice.input_at
  (origin s) (worker s) (width s) (bound s) (price s) (duration s)
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))))).
 unfold ArithmeticFusedFutureObserverChoice.input_at;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticFusedFutureObserverChoice.input;eapply transitive;[|ArithmeticFusedZeroSelection.pick].
 unfold ArithmeticTypedModelSyntax.syntax_limit;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticFusedFutureObserverChoice.hi;ArithmeticFusedZeroSelection.pick.
Defined.
Definition at_domain G s v t g gi u V q (h:derives G (start s v))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (r:derives G (strong s v t (sort g) u V))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [g;gi]))
 (child:derives G (ctx s (Succ (depth v)) (binary GExtend (context v) u)))
 (bu:derives G (Le u (allowance s))) (quoted:derives G (read s (depth v) u q)):
 derives G (declaration s v u g gi q).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (ArithmeticFusedFutureFrameEntries.domain v) (depth v) (env v))) by (field h).
 unfold declaration,ArithmeticFusedFutureModalProducts.domain.
 apply and_intro;[apply and_intro;[eapply transitive;[field rr|apply ArithmeticAdditionCancellation.extend_right]|exact bu]|].
 apply and_intro;[exact (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ h)|apply and_intro;[exact child|]].
 apply and_intro;[exact (ArithmeticFusedFutureGuardedQuotation.low_normal _ _ _ _ _ _ _ h en (and_left _ _ _ r))|].
 apply and_intro;[exact quoted|apply and_intro;[exact (ArithmeticFusedFutureGuardedLeaves.source_numeral _ _ _ _ _ h num)|]].
 apply and_intro;[|exact (sorted _ _ _ _ _ _ _ h r)].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [Succ Zero;depth v;env v;sort g;V] 3
  ltac:(field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ r))))))|apply worker_room].
Defined.
Definition declaration_result s v u g gi:=exists_block 1 (Exp (ArithmeticQuoteEnvelopes.exponent true u))
 (declaration (move_setup Datatypes.S s) (move_frame Datatypes.S v) (shift_term u) (shift_term g) (shift_term gi) (Var 0)).
Local Definition read_up G s n u q
 (h:derives G (fact (shift_term (srct (target s))) (Succ (shift_term (srcb (target s))))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [shift_term n;shift_term u;q;shift_term u])):
 derives G (read (move_setup Datatypes.S s) (shift_term n) (shift_term u) q).
Proof. unfold read;rewrite <-target_ren;exact h. Defined.
Definition construct G s v t g gi u V (h:derives G (start s v))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (r:derives G (strong s v t (sort g) u V))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [g;gi]))
 (child:derives G (ctx s (Succ (depth v)) (binary GExtend (context v) u)))
 (bu:derives G (Le u (allowance s)))
 (bs:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (allowance s)) (price s)))
 (br:derives G (Le (ArithmeticFusedDomainQuotation.capacity (allowance s)) (price s))):
 derives G (declaration_result s v u g gi).
Proof.
 pose proof (ArithmeticFusedFutureGuardedQuotation.quote _ _ _ _ _ _ _ h en (and_left _ _ _ r) bs br bu) as quoted.
 pose (B:=Exp (ArithmeticQuoteEnvelopes.exponent true u)).
 pose proof (push 1 B G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 1 B G _ en) as ee;unfold raise in ee;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in ee.
 pose proof (push 1 B G _ r) as rr;unfold raise in rr;rewrite strong_ren,ArithmeticArgumentPruning.unary_rename in rr.
 pose proof (push 1 B G _ num) as nn;unfold raise in nn;rewrite fact_rename in nn.
 pose proof (push 1 B G _ child) as cc;unfold raise in cc;rewrite context_ren,ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof (push 1 B G _ bu) as bb;unfold raise in bb;cbn [rename_formula] in bb;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in bb.
 unfold declaration_result,ArithmeticQuoteOutputSyntax.certificate in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 1 B);[|exact quoted].
 eapply (at_domain _ (move_setup Datatypes.S s) (move_frame Datatypes.S v)
  (shift_term t) (shift_term g) (shift_term gi) (shift_term u) (shift_term V) (Var 0));
 [apply under;exact hh|apply under;exact ee|apply under;exact rr|
 rewrite <-class_ren;apply under;exact nn|apply under;exact cc|apply under;exact bb|].
 apply read_up;eapply and_right;apply here.
Defined.
Definition open_declaration G s v u g gi X
 (h:derives G (declaration_result s v u g gi))
 (step:forall J f,(forall F,derives G F->derives J (rename_formula f F))->forall q,
  derives J (declaration (move_setup f s) (move_frame f v) (rename_term f u) (rename_term f g) (rename_term f gi) q)->
  derives J (rename_formula f X)):derives G X.
Proof.
 eapply (eliminate 1 (Exp (ArithmeticQuoteEnvelopes.exponent true u)));[|exact h].
 unfold raise;eapply (step _ Datatypes.S).
 - intros F H;apply under;exact (push 1 (Exp (ArithmeticQuoteEnvelopes.exponent true u)) G F H).
 - apply here.
Defined.
End ArithmeticFusedFutureGuardedBinder.
Print Assumptions ArithmeticFusedFutureGuardedBinder.sorted.
Print Assumptions ArithmeticFusedFutureGuardedBinder.aligned.
Print Assumptions ArithmeticFusedFutureGuardedBinder.at_domain.
Print Assumptions ArithmeticFusedFutureGuardedBinder.construct.
