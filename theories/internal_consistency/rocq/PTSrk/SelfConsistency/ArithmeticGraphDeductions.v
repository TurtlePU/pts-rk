(** The sound direction of term flattening, as actual first-order proof data.
    No standard-model truth theorem is used to construct these deductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticTermGraphs.
Import ListNotations.
Module ArithmeticGraphDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticTermGraphs.ArithmeticTermGraphs.
Definition graph_deduction t:forall w rho z G,
 derives G(embed(graph w rho t z))->derives G(Eq(rename_term rho t)(Var z)).
Proof.
 induction t;intros w rho z G D;cbn [graph embed embed_atom BEx rename_term] in D|-*.
 - exact D.
 - exact(symmetry G _ _ D).
 - eapply ex_elim;[exact D|].
   cbn [shift_formula rename_formula rename_term];rewrite !rename_term_comp.
   match goal with|-derives(?A::?Gs)_=>pose proof(assumption(A::Gs)A(or_introl eq_refl))as H end.
   eapply transitivity;[apply successor;eapply IHt; eapply and_left;eapply and_right;exact H|
     eapply and_right;eapply and_right;exact H].
 - eapply ex_elim;[exact D|].
   match goal with|-derives(?A::?Gs)_=>pose proof(assumption(A::Gs)A(or_introl eq_refl))as H end.
   eapply ex_elim;[eapply and_right;exact H|].
   cbn [shift_formula rename_formula rename_term];rewrite !rename_term_comp.
   match goal with|-derives(?A::?Gs)_=>pose proof(assumption(A::Gs)A(or_introl eq_refl))as J end.
   eapply transitivity;[eapply addition;[eapply IHt1;eapply and_left;eapply and_right;exact J|
      eapply IHt2;eapply and_left;eapply and_right;eapply and_right;exact J]|
      eapply and_right;eapply and_right;eapply and_right;exact J].
 - eapply ex_elim;[exact D|].
   match goal with|-derives(?A::?Gs)_=>pose proof(assumption(A::Gs)A(or_introl eq_refl))as H end.
   eapply ex_elim;[eapply and_right;exact H|].
   cbn [shift_formula rename_formula rename_term];rewrite !rename_term_comp.
   match goal with|-derives(?A::?Gs)_=>pose proof(assumption(A::Gs)A(or_introl eq_refl))as J end.
   eapply transitivity;[eapply multiplication;[eapply IHt1;eapply and_left;eapply and_right;exact J|
      eapply IHt2;eapply and_left;eapply and_right;eapply and_right;exact J]|
      eapply and_right;eapply and_right;eapply and_right;exact J].
 - eapply ex_elim;[exact D|].
   cbn [shift_formula rename_formula rename_term];rewrite !rename_term_comp.
   match goal with|-derives(?A::?Gs)_=>pose proof(assumption(A::Gs)A(or_introl eq_refl))as H end.
   eapply transitivity;[apply exponential;eapply IHt;eapply and_left;eapply and_right;exact H|
     eapply and_right;eapply and_right;exact H].
Defined.
Definition graph_soundness t w rho z:
 derives [] (Imp(embed(graph w rho t z))(Eq(rename_term rho t)(Var z))):=
 imp_intro [] _ _ (graph_deduction t w rho z [embed(graph w rho t z)] (assumption [embed(graph w rho t z)] _ (or_introl eq_refl))).
End ArithmeticGraphDeductions.
Print Assumptions ArithmeticGraphDeductions.graph_soundness.
