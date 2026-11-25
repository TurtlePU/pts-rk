(** Prepending the actual retained prefix to a guarded query preserves both
    gaps at any physical cutoff. The same observer reads the destination of
    the composed path. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters
  ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticFixedOriginInterpretation
  ArithmeticFusedFutureTyping ArithmeticFusedFutureAnchor ArithmeticFusedFutureInsertions ArithmeticFusedFutureGuardedWorld
  ArithmeticFusedInsertionPaths ArithmeticFusedFutureEntry ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedCapturedPaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module I:=ArithmeticFusedFutureInsertions.ArithmeticFusedFutureInsertions.
Module H:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Local Abbreviation wp:=W.Parameters.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation ctx P n D:=(ArithmeticCheckerFacts.fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;D]).
Local Abbreviation old:=ArithmeticFusedFutureTyping.possible.
Local Abbreviation pre:=ArithmeticFusedFutureAnchor.start.
Local Abbreviation dest a n X u V:=(H.node (Add Zero a) (Add n a) X u V).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let K:=constr:(and_right _ _ _ H0) in field K].

Definition wider G P r e h m n D t A d I0 k Y y B (room:derives G (Le e h))
  (w:derives G (W.possible (wp P r e m) n D t A d I0 k Y y B)) :
  derives G (W.possible (wp P r h m) n D t A d I0 k Y y B).
Proof.
  pose proof (and_left _ _ _ w) as ww;pose proof (and_left _ _ _ ww) as g.
  apply and_intro;[apply and_intro;[|exact (and_right _ _ _ ww)]|exact (and_right _ _ _ w)].
  apply and_intro;[field g|apply and_intro;[eapply transitive;[field g|exact room]|exact (and_right _ _ _ (and_right _ _ _ g))]].
Defined.
Definition first G P r n D t A a X e m u V data (typed:derives G (pre P n D a X e data))
  (root:derives G (Le r n)) (room:derives G (W.room (wp P r (Add a e) m)))
  (small:derives G (Le X (seed P))) (hu:derives G (off P Zero a t u)) (hv:derives G (off P Zero a A V)) :
  derives G (H.path (wp P r (Add a e) m) (H.node Zero n D t A) (dest a n X u V)).
Proof.
  pose (high:=wp P r (Add a e) m).
  assert (pay:derives G (Le a (Q.amount P))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field typed]).
  assert (original:derives G (old P n D t A a X u V)).
  { apply and_intro;[exact pay|apply and_intro;[exact small|apply and_intro;[field typed|apply and_intro;assumption]]]. }
  pose proof (W.enter G high n a Zero X root (eq_reflexivity _ _) (ArithmeticAdditionCancellation.extend_right G a e) room small) as g.
  assert (sc:derives G (ctx P n D)) by (field typed).
  pose proof (renaming _ _ S g) as pg;rewrite W.guard_ren in pg.
  pose proof (renaming _ _ S sc) as pc;rewrite ArithmeticCheckerFacts.fact_rename in pc.
  pose proof (renaming _ _ S original) as po;rewrite ArithmeticFusedFutureTyping.possible_ren in po.
  eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P a (and_left _ _ _ typed) pay)|].
  unfold shift_formula;rewrite H.path_ren,!H.node_ren.
  pose (P':=Q.rename_parameters S P). pose (arg:=shift_term a). pose (e':=shift_term e).
  match goal with |- derives ?J _ =>
    pose proof (I.realized J P' (shift_term n) (shift_term D) (shift_term t) (shift_term A)
      arg (Var 0) (shift_term X) (shift_term u) (shift_term V)
      (under _ _ _ pc) (under _ _ _ po) (and_left _ _ _ (here _ _)) (and_right _ _ _ (here _ _))) as chosen end.
  eapply (H.edge _ (W.ren S high) Zero (shift_term n) (shift_term D) (shift_term t) (shift_term A) arg (Var 0) Zero).
  - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticAdditionCancellation.extend_right].
  - apply and_intro;[apply and_intro;[apply under;exact pg|exact (and_left _ _ _ chosen)]|exact (and_right _ _ _ chosen)].
Defined.
Definition next G P r n a X u V e m d I0 k Y y B
  (ask:derives G (W.possible (wp P r e m) (Add n a) X u V d I0 k Y y B)) :
  derives G (H.path (wp P r (Add a e) m) (dest a n X u V) (H.node (Add (Add Zero a) d) (Add (Add n a) d) Y y B)).
Proof.
  eapply (H.edge _ (wp P r (Add a e) m) (Add Zero a) (Add n a) X u V d I0 k).
  - eapply left_equality;[apply addition;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply eq_reflexivity]|].
    apply ArithmeticAdditionOrder.right_monotone;field (and_left _ _ _ (and_left _ _ _ ask)).
  - eapply wider;[apply ArithmeticDigitBounds.extend_left|exact ask].
Defined.
Definition two G P r n D t A a X e m u V data d I0 k Y y B (typed:derives G (pre P n D a X e data))
  (root:derives G (Le r n)) (room:derives G (W.room (wp P r (Add a e) m)))
  (small:derives G (Le X (seed P))) (hu:derives G (off P Zero a t u)) (hv:derives G (off P Zero a A V))
  (ask:derives G (W.possible (wp P r e m) (Add n a) X u V d I0 k Y y B)) :
  derives G (H.path (wp P r (Add a e) m) (H.node Zero n D t A) (H.node (Add (Add Zero a) d) (Add (Add n a) d) Y y B)).
Proof. eapply H.compose;[exact (first G P r n D t A a X e m u V data typed root room small hu hv)
  |exact (next G P r n a X u V e m d I0 k Y y B ask)]. Defined.
Definition ordinary G P r n a X u V e m (good:derives G (H.validity (wp P r (Add a e) m) (dest a n X u V))) :
  derives G (W.all (wp P r e m) (Add n a) X u V).
Proof.
  pose proof (push 6 (I.box P) G _ good) as wide;unfold raise in wide;rewrite H.validity_ren,H.node_ren in wide.
  apply introduce,imp_intro. pose (q:=Q.up_parameters 6 P).
  eapply (H.observe _ (wp q (up 6 r) (up 6 (Add a e)) (up 6 m)) _ (Add (Add Zero (up 6 a)) (Var 5)));
    [apply under;exact wide|].
  eapply (next _ q (up 6 r) (up 6 n) (up 6 a) (up 6 X) (up 6 u) (up 6 V) (up 6 e) (up 6 m)
    (Var 5) (Var 4) (Var 3));apply here.
Defined.
Definition reenter G P r n D t A a X e m u V data (typed:derives G (pre P n D a X e data))
  (root:derives G (Le r n)) (room:derives G (W.room (wp P r (Add a e) m))) (small:derives G (Le X (seed P)))
  (hu:derives G (off P Zero a t u)) (hv:derives G (off P Zero a A V))
  (good:derives G (H.validity (wp P r (Add a e) m) (H.node Zero n D t A))) :
  derives G (W.all (wp P r e m) (Add n a) X u V).
Proof. eapply ordinary,H.transport;[exact good|exact (first G P r n D t A a X e m u V data typed root room small hu hv)]. Defined.
End ArithmeticFusedCapturedPaths.
Print Assumptions ArithmeticFusedCapturedPaths.first.
Print Assumptions ArithmeticFusedCapturedPaths.two.
Print Assumptions ArithmeticFusedCapturedPaths.reenter.
