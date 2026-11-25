(** The actual retained prefix supplies its own small-lookup certificate
    and therefore enters the restricted transport path without an oracle. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters
  ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticFixedOriginInterpretation
  ArithmeticFusedFutureTyping ArithmeticFusedFutureAnchor ArithmeticFusedFutureInsertions ArithmeticFusedFutureGuardedWorld
  ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedLookupRecovery ArithmeticFusedScopedVariablePaths
  ArithmeticFusedFutureEntry ArithmeticTypedEnvironmentSyntax StructuralCodes.
Module ArithmeticFusedScopedCaptured.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module I:=ArithmeticFusedFutureInsertions.ArithmeticFusedFutureInsertions.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Local Abbreviation wp:=W.Parameters.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation ctx P n D:=(ArithmeticCheckerFacts.fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;D]).
Local Abbreviation old:=ArithmeticFusedFutureTyping.possible.
Local Abbreviation pre:=ArithmeticFusedFutureAnchor.start.
Local Abbreviation dest a n X u V:=(ArithmeticFusedInsertionPaths.node (Add Zero a) (Add n a) X u V).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let K:=constr:(and_right _ _ _ H0) in field K].

Definition first G P r n D t A a X e m u V data (typed:derives G (pre P n D a X e data))
  (root:derives G (Le r n)) (room:derives G (W.room (wp P r (Add a e) m)))
  (small:derives G (Le X (seed P))) (hu:derives G (off P Zero a t u)) (hv:derives G (off P Zero a A V)) :
  derives G (H.path (wp P r (Add a e) m) (ArithmeticFusedInsertionPaths.node Zero n D t A) (dest a n X u V)).
Proof.
  pose (high:=wp P r (Add a e) m).
  assert (recovered:derives G (ArithmeticFusedLookupRecovery.result P (Add n a) X)).
  { eapply ArithmeticFusedLookupRecovery.construct;[exact (and_left _ _ _ typed)|].
    apply and_intro;[field (and_left _ _ _ (and_right _ _ _ typed))|apply and_intro;field typed]. }
  pose proof (renaming _ _ S recovered) as pr;rewrite ArithmeticFusedLookupRecovery.result_ren in pr.
  assert (pay:derives G (Le a (Q.amount P))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field typed]).
  assert (original:derives G (old P n D t A a X u V)).
  { apply and_intro;[exact pay|apply and_intro;[exact small|apply and_intro;[field typed|apply and_intro;assumption]]]. }
  pose proof (W.enter G high n a Zero X root (eq_reflexivity _ _) (ArithmeticAdditionCancellation.extend_right G a e) room small) as g.
  assert (sc:derives G (ctx P n D)) by (field typed).
  pose proof (renaming _ _ S g) as pg;rewrite W.guard_ren in pg.
  pose proof (renaming _ _ S sc) as pc;rewrite ArithmeticCheckerFacts.fact_rename in pc.
  pose proof (renaming _ _ S original) as po;rewrite ArithmeticFusedFutureTyping.possible_ren in po.
  eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P a (and_left _ _ _ typed) pay)|].
  unfold shift_formula;rewrite H.path_ren,!ArithmeticFusedInsertionPaths.node_ren.
  pose (P':=Q.rename_parameters S P). pose (arg:=shift_term a). pose (e':=shift_term e).
  match goal with |- derives ?J _ =>
    pose proof (I.realized J P' (shift_term n) (shift_term D) (shift_term t) (shift_term A)
      arg (Var 0) (shift_term X) (shift_term u) (shift_term V)
      (under _ _ _ pc) (under _ _ _ po) (and_left _ _ _ (here _ _)) (and_right _ _ _ (here _ _))) as chosen end.
  eapply (H.edge _ (W.ren S high) Zero (shift_term n) (shift_term D) (shift_term t) (shift_term A) arg (Var 0) Zero).
  - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticAdditionCancellation.extend_right].
  - apply and_intro;[|apply under;exact pr].
    apply and_intro;[apply and_intro;[apply under;exact pg|exact (and_left _ _ _ chosen)]|exact (and_right _ _ _ chosen)].
Defined.
Definition variable G P r n D z A p X e price u V data
 (typed:derives G (pre P n D p X e data))
 (source:derives G (ArithmeticTypingOffsetOrigin.origin P n D (unary StructuralCodes.TVar z) A))
 (root:derives G (Le r n)) (room:derives G (W.room (wp P r (Add p e) price)))
 (small:derives G (Le X (seed P)))
 (hu:derives G (off P Zero p (unary StructuralCodes.TVar z) u)) (hv:derives G (off P Zero p A V)):
 derives G (H.validity (wp P r (Add p e) price) (dest p n X u V)).
Proof.
 eapply H.transport.
 - eapply ArithmeticFusedScopedVariablePaths.from_original;[exact (and_left _ _ _ typed)|exact source].
 - exact (first _ P r n D (unary StructuralCodes.TVar z) A p X e price u V data typed root room small hu hv).
Defined.
End ArithmeticFusedScopedCaptured.
Print Assumptions ArithmeticFusedScopedCaptured.first.
Print Assumptions ArithmeticFusedScopedCaptured.variable.
