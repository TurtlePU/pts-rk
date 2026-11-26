(** Structural cases of script transport. A developed atomic operator still
    has an atomic reading, which excludes the beta arm of a superdevelopment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackConstructors
 ArithmeticReadbackNodeCases ArithmeticNormalizedInversion ArithmeticStructuralCallBounds ArithmeticBinaryConstructors
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackInduction ArithmeticDevelopedReadbackRows
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadAppView ArithmeticSuperdevelopmentBinder
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax
 ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticReadbackFunctionSyntax ArithmeticArgumentPruning.
Module ArithmeticDevelopedReadbackNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticDevelopedReadback.ArithmeticDevelopedReadback
 ArithmeticDevelopedReadbackRows.ArithmeticDevelopedReadbackRows ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation kind:=ArithmeticReadbackNodeCases.normal. Local Abbreviation first:=ArithmeticReadbackNodeCases.first_normal.
Local Abbreviation cert:=ArithmeticReadbackNodeCases.certificate_tag.
Local Ltac moved m M law:=let h:=fresh in pose proof (m _ M) as h;rewrite law in h;exact h.
Local Ltac node_ren:=repeat first [rewrite binary_rename|rewrite next_rename].
Local Ltac node_ren_h H:=repeat first [rewrite binary_rename in H|rewrite next_rename in H].
Definition binary_mono G t a b c d (L:derives G(Le c a))(R:derives G(Le d b)):
 derives G(Le (binary t c d)(binary t a b)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;assumption]. Defined.
Definition assemble G p q n a b c d A B x y l r (M:models G p)
 (src:derives G(input p (kind q)n (binary(tag q)a b)(binary(cert q)c d)(binary(tag q)A B)))
 (full:derives G(edge p n(binary(tag q)a b)(binary(tag q)x y)))
 (lc:derives G(Le l c))(rc:derives G(Le r d))
 (left:derives G(output p (first q)n x l A))(right:derives G(output p true (next q n)y r B)):
 derives G(result p (kind q)n(binary(tag q)x y)(binary(cert q)c d)(binary(tag q)A B)).
Proof.
 pose (fee:=binary_mono G (cert q)c d l r lc rc).
 apply (pack G p _ _ _ _ _ (binary(cert q)l r)fee).
 apply (ArithmeticReadbackConstructors.node G q (p 12)(p 11)(Succ(p 10))(p 13)n x y l r A B (target_normal M) left right).
 exact (charge G p _ _ _ _ _ _ _ M src full fee).
Defined.
Definition joined G p q n a b c d A B x y (M:models G p)
 (src:derives G(input p (kind q)n (binary(tag q)a b)(binary(cert q)c d)(binary(tag q)A B)))
 (full:derives G(edge p n(binary(tag q)a b)(binary(tag q)x y)))
 (lr:derives G(result p (first q)n x c A))(rr:derives G(result p true (next q n)y d B)):
 derives G(result p (kind q)n(binary(tag q)x y)(binary(cert q)c d)(binary(tag q)A B)).
Proof.
 eapply open_result;[exact lr|];intros J f l m lc left;rewrite result_ren;node_ren.
 pose proof (m _ rr) as r0;rewrite result_ren,next_rename in r0.
 eapply open_result;[exact r0|];intros K g r more rc right;rewrite result_ren;node_ren.
 eapply (assemble K (ren g(ren f p))q _ (rn g(rn f a))(rn g(rn f b)) _ _ _ _ _ _ (rn g l) r
   (move_models _ _ _ _ more (move_models _ _ _ _ m M))).
 - pose proof (more _ (m _ src)) as s;rewrite !input_ren in s;node_ren_h s;exact s.
 - pose proof (more _ (m _ full)) as s;unfold edge in s;rewrite !ArithmeticSuperdevelopmentBinder.observed_rename in s;node_ren_h s;exact s.
 - exact (more _ lc).
 - exact rc.
 - moved more left output_ren.
 - rewrite next_rename in right;exact right.
Defined.
Definition atomic_contradiction G p n A B d u (M:models G p)
 (got:derives G(result p false n (binary TLam A B)d u)):derives G Bot.
Proof.
 eapply open_result;[exact got|];intros J f c m _ read;rewrite binary_rename in read.
 exact (ArithmeticNormalizedInversion.atomic_no_lambda J _ _ _ _ _ _ _ _ _ _ (target_normal (move_models _ _ _ _ m M)) read).
Defined.
End ArithmeticDevelopedReadbackNodes.
Print Assumptions ArithmeticDevelopedReadbackNodes.joined.
