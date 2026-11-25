(** Shared ORIGINAL binder/application substitution clauses. Their replacement
    link is either a genuine Shift fact or equality for application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticClauseArguments ArithmeticConstructorInversion
  ArithmeticBinaryConstructors ArithmeticShiftFunctionality.
Module ArithmeticSubstitutionBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition clause q:=match q with PiNode=>subst_binder TPi|LamNode=>subst_binder TLam|AppNode=>subst_application end.
Definition size q:=match q with AppNode=>6|_=>7 end.
Definition replacement q:=match q with AppNode=>Var 1|_=>Var 6 end.
Definition link q T n v w:=match q with AppNode=>Eq v w|_=>fact T n Shift [Zero;v;w] end.
Lemma local_size q : local_count (clause q)=size q.
Proof. destruct q;reflexivity. Qed.
Lemma head_exact q : head (clause q)=invoke Substitute
  [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)].
Proof. destruct q;reflexivity. Qed.
Lemma link_rename q T n v w f : rename_formula f (link q T n v w)=
  link q (rename_term f T) (rename_term f n) (rename_term f v) (rename_term f w).
Proof. destruct q;cbn [link];try rewrite fact_rename;reflexivity. Qed.
Definition link_equal G q T n v w v' w' (HV:derives G (Eq v v')) (HW:derives G (Eq w w'))
  (HL:derives G (link q T n v w)) : derives G (link q T n v' w').
Proof.
  destruct q;cbn [link] in *.
  - eapply three_equal;[apply eq_reflexivity|exact HV|exact HW|exact HL].
  - eapply three_equal;[apply eq_reflexivity|exact HV|exact HW|exact HL].
  - eapply transitivity;[apply symmetry;exact HV|eapply transitivity;[exact HL|exact HW]].
Defined.
Definition link_unique G q W T v w z (HM:derives G (model W T (Succ W)))
  (HF:derives G (link q T (Succ W) v w)) (HK:derives G (link q T (Succ W) v z)) : derives G (Eq w z).
Proof.
  destruct q;cbn [link] in *.
  - eapply ArithmeticShiftFunctionality.shift_unique;[exact HM|exact HF|exact HK].
  - eapply ArithmeticShiftFunctionality.shift_unique;[exact HM|exact HF|exact HK].
  - eapply transitivity;[apply symmetry;exact HF|exact HK].
Defined.
Definition link_premise G q T n t (HC:derives G (matrix (clause q) T n t)) :
  derives G (link q (up (local_count (clause q)) T) (up (local_count (clause q)) n) (Var 1) (replacement q)).
Proof.
  destruct q;cbn [link];try apply eq_reflexivity;
  lazymatch type of HC with derives _ (matrix ?c _ _ _) =>
    exact (premise G c T n t 0 Shift [Zero;Var 1;Var 6] ltac:(cbn;lia) eq_refl HC)
  end.
Defined.
Definition first_premise G q T n t (HC:derives G (matrix (clause q) T n t)) :
  derives G (fact (up (local_count (clause q)) T) (up (local_count (clause q)) n) Substitute [Var 0;Var 1;Var 2;Var 4]).
Proof.
  destruct q;
  lazymatch type of HC with derives _ (matrix ?c _ _ _) =>
    first [exact (premise G c T n t 1 Substitute [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl HC)
    |exact (premise G c T n t 0 Substitute [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl HC)]
  end.
Defined.
Definition second_premise G q T n t (HC:derives G (matrix (clause q) T n t)) :
  derives G (fact (up (local_count (clause q)) T) (up (local_count (clause q)) n) Substitute
    [next q (Var 0);replacement q;Var 3;Var 5]).
Proof.
  destruct q;
  lazymatch type of HC with derives _ (matrix ?c _ _ _) =>
    lazymatch goal with |-derives _ (fact _ _ Substitute ?args) =>
      first [exact (premise G c T n t 2 Substitute args ltac:(cbn;lia) eq_refl HC)
      |exact (premise G c T n t 1 Substitute args ltac:(cbn;lia) eq_refl HC)]
    end
  end.
Defined.
Definition invert G q W T n k v a b u (HL:derives G (model W T n))
  (HF:derives G (fact T n Substitute [k;v;binary (tag q) a b;u])) :
  derives G (program_at [clause q] W T n (invoke Substitute [k;v;binary (tag q) a b;u])).
Proof. pose proof (ArithmeticConstructorInversion.substitution_invert G (tag q) W T n k v (pair_term a b) u HL HF) as D.
  destruct q;exact D. Defined.
End ArithmeticSubstitutionBinaryConstructors.
Print Assumptions ArithmeticSubstitutionBinaryConstructors.link_unique.
Print Assumptions ArithmeticSubstitutionBinaryConstructors.link_premise.
Print Assumptions ArithmeticSubstitutionBinaryConstructors.first_premise.
Print Assumptions ArithmeticSubstitutionBinaryConstructors.second_premise.
Print Assumptions ArithmeticSubstitutionBinaryConstructors.invert.
