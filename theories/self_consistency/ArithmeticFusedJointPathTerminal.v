(** At a reached lambda vertex, quote the surviving declaration in the
    selected source table and apply the original abstraction rule within
    the common residual allowance of its three premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedModelExistence ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetCarrier ArithmeticNormalQuotation ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecovery
 ArithmeticScopeCarrier ArithmeticFusedDomainQuotation ArithmeticQuoteOutputSyntax ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticFusedFuturePhysicalAssembly
 ArithmeticFusedFutureGuardedQuotation ArithmeticFusedZeroSelection ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalAbstractions ArithmeticFusedFutureModalProducts
 ArithmeticFusedResidualObservation ArithmeticFusedGradedPaths ArithmeticFusedGradedLookup
 ArithmeticFusedJointPathLambda ArithmeticFusedJointPathClassifier ArithmeticFusedPathAnnotation.
Module ArithmeticFusedJointPathTerminal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module MW:=ArithmeticFusedFutureModalWorld.ArithmeticFusedFutureModalWorld.
Module M:=ArithmeticFusedFutureModalAbstractions.ArithmeticFusedFutureModalAbstractions.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation lam:=(binary StructuralCodes.TLam).
Local Abbreviation pi:=(binary StructuralCodes.TPi).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation rn:=rename_term.
Local Abbreviation ctx q n D:=(fact (Q.scope_table q) (Succ (Q.scope_bound q)) Context [n;D]).
Local Abbreviation nat0 q r i:=(fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [r;i]).
Local Abbreviation read q n b c:=(fact (Q.src_aux q) (Succ (Q.src_bound q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;b;c;b]).
Local Abbreviation quoted q n b:=(ArithmeticQuoteOutputSyntax.certificate true (Q.src_bound q) (Q.src_aux q) n b).
Local Abbreviation small:=ArithmeticFusedDomainQuotation.small.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h) in field h'].

Definition quote_model G q limit J n b (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (sq:derives G (Le (ArithmeticScopePolynomialRecovery.capacity (invoke Scope [limit;limit])) (Q.src_bound q)))
 (qc:derives G (Le (ArithmeticFusedDomainQuotation.capacity limit) (Q.src_bound q)))
 (mj:derives G (ArithmeticNormalizedFacts.model (small limit) (Q.src_original q) (Succ (Q.src_bound q)) J (Succ (small limit))))
 (bn:derives G (Le n limit)) (bb:derives G (Le b limit)) (nf:derives G (A.normal q n b)):
 derives G (quoted q n b).
Proof.
 pose proof (ArithmeticTypingOffsetSetup.source_original G q m) as mo.
 pose proof (ArithmeticTypingOffsetSetup.source_auxiliary G q m) as ma.
 pose proof (ArithmeticScopeCarrier.field_limit G limit n b bn bb) as bound0.
 eapply ArithmeticNormalQuotation.quote_normal;[exact mj|exact ma|exact qc|].
 eapply (ArithmeticRawNormalRecovery.recover _ true);[exact ma|exact mo|exact mj|apply reflexive|exact nf| |exact bound0].
 eapply ArithmeticScopePolynomialRecovery.recover;[exact (ArithmeticTypingOffsetModels.scope_original _ _ m)|exact mo|exact sq|
   exact (ArithmeticTypingOffsetCarrier.normal_subject G q n b m nf)|exact bound0].
Defined.

Definition quote G s v w Z (ready:R.ready G s v w Z) n b
 (limit:=ArithmeticFusedEnvironmentWidth.limit (bound s)) (bn:derives G (Le n limit)) (bb:derives G (Le b limit))
 (nf:derives G (A.normal (target s) n b)):derives G (quoted (target s) n b).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started)) as valid.
 pose proof (ArithmeticFusedPhysicalPrices.scope_room G s v w Z ready) as scope.
 assert (capacity:derives G (Le (ArithmeticFusedDomainQuotation.capacity limit) (Q.src_bound (target s)))).
 { apply ArithmeticFusedFutureGuardedQuotation.credit;rewrite (R.price_eq ready).
   unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. }
 pose proof (renaming _ _ S valid) as mv;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mv.
 change (derives G (Le (ArithmeticScopePolynomialRecovery.capacity (invoke Scope [limit;limit])) (Q.src_bound (target s)))) in scope.
 pose proof (renaming _ _ S scope) as sq;cbn [rename_formula] in sq;
 rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticCallSyntax.invoke_rename in sq.
 pose proof (renaming _ _ S capacity) as qc;cbn [rename_formula] in qc;rewrite ArithmeticFusedDomainQuotation.capacity_rename in qc.
 pose proof (renaming _ _ S nf) as fn;unfold A.normal in fn;rewrite fact_rename in fn.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (small limit) (Q.src_original (target s)) (Succ (Q.src_bound (target s))) (Succ (small limit)))|].
 unfold shift_formula;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 eapply (quote_model _ (Q.rename_parameters S (target s)) (shift_term limit) (Var 0) (shift_term n) (shift_term b));
 [apply under;exact mv|apply under;exact sq|apply under;exact qc| |apply under;exact (renaming _ _ S bn)|
 apply under;exact (renaming _ _ S bb)|apply under;exact fn].
 unfold shift_term;rewrite <-ArithmeticFusedDomainQuotation.small_rename;eapply and_right;apply here.
Defined.

Definition facts p a n D b t B r i z j:=And (Le n (W.price p)) (And (Le b (W.price p))
 (And (ctx (W.core p) n D) (And (ctx (W.core p) (Succ n) (ext D b))
 (And (A.normal (W.core p) n b) (And (A.normal (W.core p) (Succ n) B)
 (And (nat0 (W.core p) r i) (And (Le (sort r) (Q.src_bound (W.core p)))
 (And (nat0 (W.core p) z j) (And (Le (sort z) (Q.src_bound (W.core p)))
 (And (O.terminal p a n D b (sort r)) (And (O.terminal p a (Succ n) (ext D b) B (sort z))
 (O.terminal p a (Succ n) (ext D b) t B)))))))))))).
Lemma facts_ren p a n D b t B r i z j f:rename_formula f (facts p a n D b t B r i z j)=
 facts (W.ren f p) (rn f a) (rn f n) (rn f D) (rn f b) (rn f t) (rn f B) (rn f r) (rn f i) (rn f z) (rn f j).
Proof. unfold facts,A.normal;cbn [rename_formula];rewrite !fact_rename,!O.terminal_ren;
 cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition at_extent G p a n D b t B r i z j c e (model0:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (f:derives G (facts p a n D b t B r i z j)) (rc:derives G (read (W.core p) n b c))
 (paid:derives G (Le (Add a e) (W.reach p))) :derives G (W.all (O.window p e) n D (lam b t) (pi b B)).
Proof.
 pose proof (O.select G p a n D b (sort r) e ltac:(field f) paid) as da.
 pose proof (O.select G p a (Succ n) (ext D b) B (sort z) e ltac:(field f) paid) as co.
 pose proof (O.select G p a (Succ n) (ext D b) t B e ltac:(field f) paid) as subterm.
 apply (M.abstraction G (MW.Retained (O.window p e)) n D b B t r i z j c);[exact model0|].
 unfold M.data,ArithmeticFusedFutureModalProducts.domain,ArithmeticFusedFutureModalProducts.codomain.
 repeat first [assumption|solve [field f]|apply and_intro].
Defined.
Definition from_read G p a n D b t B r i z j c (model0:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (f:derives G (facts p a n D b t B r i z j)) (rc:derives G (read (W.core p) n b c)):
 derives G (O.terminal p a n D (lam b t) (pi b B)).
Proof.
 pose proof (push 1 (W.reach p) G _ f) as row;unfold raise in row;rewrite facts_ren in row.
 pose proof (push 1 (W.reach p) G _ model0) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 1 (W.reach p) G _ rc) as cr;unfold raise in cr;rewrite fact_rename in cr.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 unfold O.allowance,up;rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (at_extent _ (W.up0 1 p) (up 1 a) (up 1 n) (up 1 D) (up 1 b) (up 1 t) (up 1 B)
  (up 1 r) (up 1 i) (up 1 z) (up 1 j) (up 1 c) (Var 0));[apply under;exact m|apply under;exact row|apply under;exact cr|apply here].
Defined.
Definition from_quote G p a n D b t B r i z j (model0:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (f:derives G (facts p a n D b t B r i z j)) (rc:derives G (quoted (W.core p) n b)):
 derives G (O.terminal p a n D (lam b t) (pi b B)).
Proof.
 pose proof (renaming _ _ S f) as row;rewrite facts_ren in row.
 pose proof (renaming _ _ S model0) as m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 eapply ex_elim;[exact rc|]. unfold shift_formula;rewrite O.terminal_ren,!ArithmeticBinaryConstructors.binary_rename.
 eapply (from_read _ (W.ren S p) (shift_term a) (shift_term n) (shift_term D) (shift_term b) (shift_term t) (shift_term B)
  (shift_term r) (shift_term i) (shift_term z) (shift_term j) (Var 0));[apply under;exact m|apply under;exact row|].
 eapply and_right;eapply and_right;apply here.
Defined.

Definition reached G s v w Z (ready:R.ready G s v w Z) root reach g N H V T0 r i ann0 child0 N' H' V' T' z j cl base
 (p:=ArithmeticFusedJointPathLambda.physical s root reach g N H V T0 r ann0 child0)
 (p':=ArithmeticFusedJointPathLambda.physical s root reach (Succ g) N' H' V' T' z cl Zero) a n D b t B
 (parent:derives G (ArithmeticFusedJointPathLambda.vertex p a n D b t B)) (codomain:derives G (ArithmeticFusedJointPathClassifier.value p' base a (Succ n) (ext D b) B))
 (at_ann:derives G (O.validity (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) g ann0))
 (at_body:derives G (O.validity (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (Succ g) child0))
 (at_type:derives G (O.validity (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (Succ g) cl))
 (grade_r:derives G (nat0 (target s) r i)) (grade_z:derives G (nat0 (target s) z j))
 (fit_r:derives G (Le (sort r) (Q.src_bound (target s)))) (fit_z:derives G (Le (sort z) (Q.src_bound (target s))))
 (depth:derives G (Le n (bound s))):derives G (O.terminal (ArithmeticFusedJointPathLambda.world p) a n D (lam b t) (pi b B)).
Proof.
 assert (bn:derives G (Le n (W.price (ArithmeticFusedJointPathLambda.world p)))) by
 (eapply transitive;[exact depth|apply ArithmeticAdditionCancellation.extend_right]).
 assert (bb:derives G (Le b (W.price (ArithmeticFusedJointPathLambda.world p)))) by
 (eapply transitive;[field (and_left _ _ _ parent)|apply ArithmeticDigitBounds.extend_left]).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parent))) as parent_state.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parent))) as body.
 eapply (from_quote G (ArithmeticFusedJointPathLambda.world p) a n D b t B r i z j);
 [exact (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started))| |
 exact (quote G s v w Z ready n b bn bb (and_left _ _ _ (and_left _ _ _ parent)))].
 unfold facts;repeat first [assumption|solve [field (and_right _ _ _ parent_state)]
 |solve [field (and_right _ _ _ (and_left _ _ _ body))]|solve [field (and_left _ _ _ parent)]
 |solve [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ codomain)))]
 |solve [eapply O.observe;[exact at_ann|field parent]]
 |solve [eapply O.observe;[exact at_body|field body]]
 |solve [eapply O.observe;[exact at_type|field codomain]]|apply and_intro].
Defined.
End ArithmeticFusedJointPathTerminal.
Print Assumptions ArithmeticFusedJointPathTerminal.quote.
Print Assumptions ArithmeticFusedJointPathTerminal.reached.
