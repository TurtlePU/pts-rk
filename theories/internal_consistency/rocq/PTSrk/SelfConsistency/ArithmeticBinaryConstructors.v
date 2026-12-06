(** Shared actual EA constructor laws for product, lambda and application.
    The mode is proof metadata; all clauses and source constructors are original. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticPairDeductions
  ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticClauseArguments ArithmeticCheckerFacts ArithmeticConstructorInversion.
Module ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Inductive mode:=PiNode|LamNode|AppNode.
Definition tag q:=match q with PiNode=>TPi|LamNode=>TLam|AppNode=>TApp end.
Definition clause q:=match q with PiNode=>shift_binder TPi|LamNode=>shift_binder TLam|AppNode=>shift_application end.
Definition next q k:=match q with AppNode=>k|_=>Succ k end.
Lemma local_size q : local_count (clause q)=5.
Proof. destruct q;reflexivity. Qed.
Lemma head_exact q : head (clause q)=invoke Shift
  [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)].
Proof. destruct q;reflexivity. Qed.
Lemma next_rename q k f : rename_term f (next q k)=next q (rename_term f k).
Proof. destruct q;reflexivity. Qed.
Lemma binary_rename tag a b f : rename_term f (binary tag a b)=binary tag (rename_term f a) (rename_term f b).
Proof. unfold binary,unary,atom;rewrite !pair_rename,numeral_rename;reflexivity. Qed.
Definition next_equal G q a b (H:derives G (Eq a b)) : derives G (Eq (next q a) (next q b)).
Proof. destruct q;cbn [next];try apply successor;exact H. Defined.
Definition binary_equal G tag a b x y (HA:derives G (Eq a x)) (HB:derives G (Eq b y)) :
  derives G (Eq (binary tag a b) (binary tag x y)).
Proof. unfold binary,unary;apply pair_equal;[apply eq_reflexivity|apply pair_equal;assumption]. Defined.
Definition binary_first G tag a b x y (H:derives G (Eq (binary tag a b) (binary tag x y))) : derives G (Eq a x).
Proof. eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact H. Defined.
Definition binary_second G tag a b x y (H:derives G (Eq (binary tag a b) (binary tag x y))) : derives G (Eq b y).
Proof. eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact H. Defined.
Definition first_bound G tag a b : derives G (Le (Succ a) (binary tag a b)).
Proof. eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition second_bound G tag a b : derives G (Le (Succ b) (binary tag a b)).
Proof. eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition first_premise G q T n t (HC:derives G (matrix (clause q) T n t)) :
  derives G (fact (up 5 T) (up 5 n) Shift [Var 0;Var 1;Var 3]).
Proof. destruct q;
  lazymatch type of HC with derives _ (matrix ?c _ _ _) =>
    exact (premise G c T n t 0 Shift [Var 0;Var 1;Var 3] ltac:(cbn;lia) eq_refl HC)
  end. Defined.
Definition second_premise G q T n t (HC:derives G (matrix (clause q) T n t)) :
  derives G (fact (up 5 T) (up 5 n) Shift [next q (Var 0);Var 2;Var 4]).
Proof. destruct q;
  lazymatch type of HC with derives _ (matrix ?c _ _ _) =>
    lazymatch goal with |-derives _ (fact _ _ Shift ?args) =>
      exact (premise G c T n t 1 Shift args ltac:(cbn;lia) eq_refl HC)
    end
  end. Defined.
Definition invert G q W T n k a b u (HL:derives G (model W T n))
  (HF:derives G (fact T n Shift [k;binary (tag q) a b;u])) :
  derives G (program_at [clause q] W T n (invoke Shift [k;binary (tag q) a b;u])).
Proof. pose proof (ArithmeticConstructorInversion.shift_invert G (tag q) W T n k (pair_term a b) u HL HF) as D.
  destruct q;exact D. Defined.
End ArithmeticBinaryConstructors.
Print Assumptions ArithmeticBinaryConstructors.first_bound.
Print Assumptions ArithmeticBinaryConstructors.second_bound.
Print Assumptions ArithmeticBinaryConstructors.first_premise.
Print Assumptions ArithmeticBinaryConstructors.second_premise.
Print Assumptions ArithmeticBinaryConstructors.invert.
