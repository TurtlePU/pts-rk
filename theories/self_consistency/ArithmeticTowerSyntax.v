(** Literal arithmetic certificates for towers starting at two. The workspace
    bound, digit width and table are ordinary existentially quantified numbers.
    The matrix is bounded; the last digit is the exact claimed tower value.
    A separate available-prefix formula omits the last-value query, which must
    be recovered from the checked last row before identifying the two domains. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTableDigits
  ArithmeticBoundedDigits ArithmeticFormulaScopes ArithmeticClauseFormula.
Module ArithmeticTowerSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticFormulaScopes.ArithmeticFormulaScopes ArithmeticClauseFormula.ArithmeticClauseFormula.

Definition two:=Succ (Succ Zero).
Definition workspace M:=Exp (Mul (Succ M) (Succ M)).
Definition node T b M i:=BEx M
  (And (digitF (shift_term T) (shift_term b) (shift_term i) (Var 0))
    (Or (And (Eq (shift_term i) Zero) (Eq (Var 0) two))
      (BEx (shift_term i)
        (And (Eq (shift_term (shift_term i)) (Succ (Var 0)))
          (BEx (shift_term (shift_term M))
            (And (digitF (up3 T) (up3 b) (Var 1) (Var 0))
              (Eq (Var 2) (Exp (Var 0))))))))).
Definition segment h M b T:=And (Le h M)
  (And (Le b (Succ M)) (And (Le T (workspace M))
    (BAll h (node (shift_term T) (shift_term b) (shift_term M) (Var 0))))).
Definition available h:=Ex (Ex (Ex (segment (up3 h) (Var 2) (Var 1) (Var 0)))).
Definition tower h B:=Ex (Ex (Ex
  (And (segment (up3 h) (Var 2) (Var 1) (Var 0))
    (digitF (Var 0) (Var 1) (up3 h) (up3 B))))).
Definition tower_domain:=Ex (tower (Var 1) (Var 0)).

Theorem node_bounded T b M i : bounded (node T b M i).
Proof. unfold node;repeat first [apply digit_bounded|constructor]. Qed.
Theorem segment_bounded h M b T : bounded (segment h M b T).
Proof. unfold segment;repeat first [apply node_bounded|constructor]. Qed.
Theorem tower_matrix_bounded h B : bounded
  (And (segment (up3 h) (Var 2) (Var 1) (Var 0))
    (digitF (Var 0) (Var 1) (up3 h) (up3 B))).
Proof. constructor;[apply segment_bounded|apply digit_bounded]. Qed.
Theorem domain_scope : formula_scope 1 tower_domain.
Proof. vm_compute;repeat split;repeat constructor. Qed.
End ArithmeticTowerSyntax.
Print Assumptions ArithmeticTowerSyntax.node_bounded.
Print Assumptions ArithmeticTowerSyntax.tower_matrix_bounded.
Print Assumptions ArithmeticTowerSyntax.domain_scope.
