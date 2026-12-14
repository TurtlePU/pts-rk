(** Pay the context bill once for the prescribed source-relative offset
    width. All binder tapes use this same reserve. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticScopeCarrier ArithmeticOffsetShiftEnvelopes.
From ManuscriptCutContext Require Context.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition images W:=ArithmeticOffsetShiftEnvelopes.limit(ArithmeticScopeCarrier.scope_limit W).
Definition levels:=ArithmeticTermTowerBounds.height(images(Var 0)).
Lemma images_price G W:le G(images W)(it levels W).
Proof.
 exact(ArithmeticTermTowerBounds.expression_bound (images(Var 0)) G (fun _=>W) W (fun _=>reflexive _ _)).
Qed.
Lemma fits G W U k (size:le G U(it k W)):le G(Context.fee W U)(it(82+Nat.max 336 k)W).
Proof.
 unfold Context.fee,Context.borrowed.
 change(le G(it 80(Add(it 336 W)U))(it(80+(2+Nat.max 336 k))W)).
 rewrite (ArithmeticTermTowerBounds.iterate_add 80),(ArithmeticTermTowerBounds.iterate_add 2).
 apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound.
 - apply ArithmeticTermTowerBounds.height_monotone;lia.
 - eapply transitive;[exact size|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Definition stages:=82+Nat.max 336 levels.
Lemma canonical G W U(size:le G U(images W)):le G(Context.fee W U)(it stages W).
Proof. apply fits;exact(transitive _ _ _ _ size(images_price G W)). Qed.
Eval vm_compute in (levels,stages).
Print Assumptions canonical.
