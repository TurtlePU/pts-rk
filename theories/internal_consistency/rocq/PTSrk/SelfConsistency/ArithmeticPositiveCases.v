(** Literal head and premise projections for the three Positive clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCallSyntax
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticCheckerFacts.
Module ArithmeticPositiveCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition tag (odd:bool):=if odd then POdd else PEven.
Definition constructor odd x:=unary (tag odd) x.
Definition value (odd:bool) x:=if odd then Succ (Add x x) else Add x x.
Definition digit_clause (odd:bool):=if odd then positive_odd else positive_even.
Lemma locals odd : local_count (digit_clause odd)=2.
Proof. destruct odd;reflexivity. Qed.
Lemma constructor_rename odd x f : rename_term f (constructor odd x)=constructor odd (rename_term f x).
Proof. unfold constructor,unary,atom;rewrite pair_rename,numeral_rename;reflexivity. Qed.
Lemma value_rename odd x f : rename_term f (value odd x)=value odd (rename_term f x).
Proof. destruct odd;reflexivity. Qed.
Lemma constructor_up odd x k : up k (constructor odd x)=constructor odd (up k x).
Proof. apply constructor_rename. Qed.
Lemma value_up odd x k : up k (value odd x)=value odd (up k x).
Proof. apply value_rename. Qed.
Definition value_equal G odd x y (H:derives G (Eq x y)) : derives G (Eq (value odd x) (value odd y)).
Proof. destruct odd;cbn [value];[apply successor|];apply addition;exact H. Defined.
Definition one_head G T n x y (H:derives G (matrix positive_one T n (invoke Positive [x;y]))) :
  derives G (Eq (invoke Positive [Succ Zero;Succ Zero]) (invoke Positive [x;y])).
Proof. pose proof (and_left _ _ _ H) as D;change (derives G
  (Eq (invoke Positive [Succ Zero;Succ Zero]) (up 0 (invoke Positive [x;y])))) in D.
  unfold up in D;rewrite term_identity in D;exact D.
Defined.
Definition digit_head G odd T n x y (H:derives G (matrix (digit_clause odd) T n (invoke Positive [x;y]))) :
  derives G (Eq (invoke Positive [constructor odd (Var 0);value odd (Var 1)])
    (invoke Positive [up 2 x;up 2 y])).
Proof.
  pose proof (and_left _ _ _ H) as D.
  change (derives G (Eq (head (digit_clause odd)) (up (local_count (digit_clause odd)) (invoke Positive [x;y])))) in D.
  rewrite locals in D;unfold up in D;rewrite invoke_rename in D;cbn [map] in D.
  destruct odd;exact D.
Defined.
Definition digit_fact G odd T n t (H:derives G (matrix (digit_clause odd) T n t)) :
  derives G (fact (up 2 T) (up 2 n) Positive [Var 0;Var 1]).
Proof.
  destruct odd;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as D;
    change (derives G (inst (invoke Positive [Var 0;Var 1]) (predicate (up 2 T) (up 2 n)))) in D;
    rewrite predicate_inst in D;exact D.
Defined.
End ArithmeticPositiveCases.
Print Assumptions ArithmeticPositiveCases.digit_head.
Print Assumptions ArithmeticPositiveCases.digit_fact.
