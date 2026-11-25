(** Form the original product at a reached vertex from its two terminal
    observations. The accumulated cost is shared by the two projections. *)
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
 ArithmeticFusedJointPathLambda ArithmeticFusedJointPathClassifier ArithmeticFusedPathAnnotation ArithmeticFusedFutureInsertions ArithmeticFusedPrepaidTerminalLift ArithmeticFusedFutureModalProducts.
Module ArithmeticFusedFramedTerminalProduct.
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
Module M:=ArithmeticFusedFutureModalProducts.ArithmeticFusedFutureModalProducts.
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

Definition at_price (p:W.parameters) price:=W.Parameters (W.core p) (W.root p) (W.reach p) price.
Lemma price_ren p price f:W.ren f (at_price p price)=at_price (W.ren f p) (rn f price).
Proof. reflexivity. Qed.
Definition reprice_all G p pr n D t B (room:derives G (W.room p)) (all0:derives G (W.all p n D t B)):
 derives G (W.all (at_price p pr) n D t B).
Proof.
 pose (b:=ArithmeticFusedFutureInsertions.box (W.core p)).
 pose proof (push 6 b G _ room) as rm;unfold raise in rm;rewrite W.room_ren in rm.
 pose proof (push 6 b G _ all0) as row;unfold raise in row;rewrite W.all_ren in row.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |- derives (?cl::?J) _=>pose proof (here J cl) as req end.
 eapply (W.use _ (W.up0 6 p) (up 6 n) (up 6 D) (up 6 t) (up 6 B) (Var 5) (Var 4) (Var 3) (Var 2));
 [apply under;exact row|].
 apply and_intro;[|exact (and_right _ _ _ req)].
 destruct p as [q r e m];exact (ArithmeticFusedPrepaidTerminalLift.reprice _ (W.up0 6 (W.Parameters q r e pr)) (up 6 m)
  (Var 5) (Var 4) (up 6 n) (up 6 D) (Var 3) (Var 2) (and_left _ _ _ req) (under _ _ _ rm)).
Defined.
Definition facts p pr a n D A B r i z j s l:=And (Le n pr) (And (Le A pr)
 (And (ctx (W.core p) n D) (And (ctx (W.core p) (Succ n) (ext D A)) (And (A.normal (W.core p) n A)
 (And (nat0 (W.core p) r i) (And (Le (sort r) (Q.src_bound (W.core p)))
 (And (nat0 (W.core p) z j) (And (Le (sort z) (Q.src_bound (W.core p))) (And (nat0 (W.core p) s l)
 (And (fact (Q.src_original (W.core p)) (Succ (Q.src_bound (W.core p))) Maximum [Succ i;j;l])
 (And (O.terminal p a n D A (sort r)) (O.terminal p a (Succ n) (ext D A) B (sort z))))))))))))).
Lemma facts_ren p pr a n D A B r i z j s l f:rename_formula f (facts p pr a n D A B r i z j s l)=
 facts (W.ren f p) (rn f pr) (rn f a) (rn f n) (rn f D) (rn f A) (rn f B) (rn f r) (rn f i) (rn f z) (rn f j) (rn f s) (rn f l).
Proof. unfold facts,A.normal;cbn [rename_formula];rewrite !fact_rename,!O.terminal_ren;
 cbn [map rename_term];rewrite !ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition at_extent G p pr a n D A B r i z j s l c e (model0:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (wide:derives G (W.room (at_price p pr))) (base:derives G (W.room p))
 (row:derives G (facts p pr a n D A B r i z j s l)) (rc:derives G (read (W.core p) n A c))
 (paid:derives G (Le (Add a e) (W.reach p))):
 derives G (W.all (O.window p e) n D (pi A B) (sort s)).
Proof.
 pose proof (reprice_all G (O.window p e) pr n D A (sort r) base (O.select G p a n D A (sort r) e ltac:(field row) paid)) as dom.
 pose proof (reprice_all G (O.window p e) pr (Succ n) (ext D A) B (sort z) base
   (O.select G p a (Succ n) (ext D A) B (sort z) e ltac:(field row) paid)) as cod.
 pose (big:=at_price (O.window p e) pr).
 eapply (reprice_all G big (W.price p));[exact wide|].
 apply (M.product G (MW.Retained big) n D A B r i z j s l c);[exact model0|].
 unfold M.data,M.domain,M.codomain;repeat first [assumption|solve [field row]|apply and_intro].
Defined.
Definition from_read G p pr a n D A B r i z j s l c (model0:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (wide:derives G (W.room (at_price p pr))) (base:derives G (W.room p))
 (row:derives G (facts p pr a n D A B r i z j s l)) (rc:derives G (read (W.core p) n A c)):
 derives G (O.terminal p a n D (pi A B) (sort s)).
Proof.
 pose (b:=W.reach p).
 pose proof (push 1 b G _ model0) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 1 b G _ row) as rr;unfold raise in rr;rewrite facts_ren in rr.
 pose proof (push 1 b G _ wide) as ww;unfold raise in ww;rewrite W.room_ren,price_ren in ww.
 pose proof (push 1 b G _ base) as bb;unfold raise in bb;rewrite W.room_ren in bb.
 pose proof (push 1 b G _ rc) as cc;unfold raise in cc;rewrite fact_rename in cc.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;unfold O.allowance,up;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (at_extent _ (W.up0 1 p) (up 1 pr) (up 1 a) (up 1 n) (up 1 D) (up 1 A) (up 1 B) (up 1 r) (up 1 i)
 (up 1 z) (up 1 j) (up 1 s) (up 1 l) (up 1 c) (Var 0));first [apply under;assumption|apply here].
Defined.
Definition from_quote G p pr a n D A B r i z j s l (model0:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (wide:derives G (W.room (at_price p pr))) (base:derives G (W.room p))
 (row:derives G (facts p pr a n D A B r i z j s l)) (rc:derives G (quoted (W.core p) n A)):
 derives G (O.terminal p a n D (pi A B) (sort s)).
Proof.
 pose proof (renaming _ _ S model0) as m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (renaming _ _ S row) as rr;rewrite facts_ren in rr.
 pose proof (renaming _ _ S wide) as ww;rewrite W.room_ren,price_ren in ww.
 pose proof (renaming _ _ S base) as bb;rewrite W.room_ren in bb.
 eapply ex_elim;[exact rc|]. unfold shift_formula;rewrite O.terminal_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (from_read _ (W.ren S p) (shift_term pr) (shift_term a) (shift_term n) (shift_term D) (shift_term A) (shift_term B)
 (shift_term r) (shift_term i) (shift_term z) (shift_term j) (shift_term s) (shift_term l) (Var 0));
 first [apply under;assumption|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticFusedFramedTerminalProduct.
Print Assumptions ArithmeticFusedFramedTerminalProduct.from_quote.
