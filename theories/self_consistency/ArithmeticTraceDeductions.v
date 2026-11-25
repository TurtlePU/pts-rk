(** Checked elimination of all graph and bounded-witness auxiliaries. The
    conclusion is the literal functional arithmetic trace specification. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticFormulaSubstitution ArithmeticTermGraphs
 ArithmeticGraphDeductions ArithmeticTraceSyntax.
Import ListNotations.
Module ArithmeticTraceDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
 ArithmeticTermGraphs.ArithmeticTermGraphs ArithmeticGraphDeductions.ArithmeticGraphDeductions
 ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Definition order_left G s t u(d:derives G(Eq s t))(e:derives G(Le s u)):
 derives G(Le t u).
Proof.
 pose proof(eq_subst G s t(Le(Var 0)(shift_term u)))as H.
 cbn [inst subst_formula subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact(H d e).
Defined.
Definition order_right G s t u(d:derives G(Eq s t))(e:derives G(Le u s)):
 derives G(Le u t).
Proof.
 pose proof(eq_subst G s t(Le(shift_term u)(Var 0)))as H.
 cbn [inst subst_formula subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact(H d e).
Defined.
Definition flatten_deduction A:forall w rho G,
 derives G(embed(flatten w rho A))->derives G(rename_formula rho(functional A)).
Proof.
 induction A;intros w rho G D;cbn [flatten functional flatten_atom embed BEx rename_formula] in D|-*.
 - eapply ex_elim;[exact D|].
   match goal with|-derives(?B::?Gs)_=>pose proof(assumption(B::Gs)B(or_introl eq_refl))as H end.
   eapply ex_elim;[eapply and_right;exact H|].
   cbn [shift_formula rename_formula rename_term];rewrite !rename_term_comp.
   match goal with|-derives(?B::?Gs)_=>pose proof(assumption(B::Gs)B(or_introl eq_refl))as J end.
   eapply transitivity;[eapply graph_deduction;eapply and_left;eapply and_right;exact J|].
   eapply transitivity;[eapply and_right;eapply and_right;eapply and_right;exact J|].
   apply symmetry;eapply graph_deduction;eapply and_left;eapply and_right;eapply and_right;exact J.
 - eapply ex_elim;[exact D|].
   match goal with|-derives(?B::?Gs)_=>pose proof(assumption(B::Gs)B(or_introl eq_refl))as H end.
   eapply ex_elim;[eapply and_right;exact H|].
   cbn [shift_formula rename_formula rename_term];rewrite !rename_term_comp.
   match goal with|-derives(?B::?Gs)_=>pose proof(assumption(B::Gs)B(or_introl eq_refl))as J end.
   eapply order_left;[apply symmetry;eapply graph_deduction;eapply and_left;eapply and_right;exact J|].
   eapply order_right;[apply symmetry;eapply graph_deduction;eapply and_left;eapply and_right;eapply and_right;exact J|].
   eapply and_right;eapply and_right;eapply and_right;exact J.
 - exact D.
 - apply and_intro;[eapply IHA1;eapply and_left|eapply IHA2;eapply and_right];exact D.
 - eapply or_elim;[exact D| |];[apply or_left;eapply IHA1|apply or_right;eapply IHA2];
     apply assumption;left;reflexivity.
 - cbn [BAll rename_formula rename_term shift_term] in D|-*.
   apply all_intro;apply imp_intro;eapply IHA.
   pose proof(renaming _ _ S D)as R.
   pose proof(all_elim _ _ (Var 0)R)as E.
   change(derives(map shift_formula G)(inst(Var 0)(rename_formula(lift_rename S)
     (Imp(Le(Var 0)(Var(S(rho n))))(embed(flatten(S w)(lift_rename rho)A))))))in E.
   rewrite instantiate_lift_shift in E.
   eapply imp_elim;[eapply weaken;[|exact E];intros B HB;right;exact HB|].
   apply assumption;left;reflexivity.
 - eapply ex_elim;[exact D|].
   cbn [shift_formula rename_formula].
   eapply(ex_intro _ _ (Var 0));rewrite instantiate_lift_shift.
   eapply IHA;eapply and_right;apply assumption;left;reflexivity.
Defined.
Definition flatten_soundness A w rho:
 derives [] (Imp(embed(flatten w rho A))(rename_formula rho(functional A))):=
 imp_intro [] _ _ (flatten_deduction A w rho [embed(flatten w rho A)]
   (assumption [embed(flatten w rho A)] _ (or_introl eq_refl))).

Theorem flatten_standard_sound A:forall w rho e,
 holds e(embed(flatten w rho A))->holds(fun i=>e(rho i))(functional A).
Proof.
 induction A;intros w rho e H;
 cbn [flatten flatten_atom embed BEx BAll holds embed_atom functional term_value shift_term rename_term extend] in H|-*.
 - destruct H as[x[Hx[y[Hy[HS[HT HE]]]]]].
   pose proof(graph_sound _ _ _ _ _ HS)as ES;pose proof(graph_sound _ _ _ _ _ HT)as ET;
   cbn [extend] in ES,ET,HE;congruence.
 - destruct H as[x[Hx[y[Hy[HS[HT HE]]]]]].
   pose proof(graph_sound _ _ _ _ _ HS)as ES;pose proof(graph_sound _ _ _ _ _ HT)as ET;
   cbn [extend] in ES,ET,HE;rewrite ES,ET;exact HE.
 - exact H.
 - destruct H;split;[eapply IHA1|eapply IHA2];eauto.
 - destruct H;[left;eapply IHA1|right;eapply IHA2];eauto.
 - intros x Hx;apply(holds_ext(functional A)
    (fun i=>extend x e(lift_rename rho i))(extend x(fun i=>e(rho i))));
    [intros[|i];reflexivity|eapply IHA;apply H,Hx].
 - destruct H as[x[Hx H]];exists x;apply(holds_ext(functional A)
    (fun i=>extend x e(lift_rename rho i))(extend x(fun i=>e(rho i))));
    [intros[|i];reflexivity|eapply IHA;exact H].
Qed.
Theorem flatten_standard_exact A v:
 (exists W,holds(extend W v)(embed(flatten 0 S A)))<->holds v(functional A).
Proof.
 split;[intros[W H];exact(flatten_standard_sound A 0 S(extend W v)H)|].
 intro H;destruct(realization_complete A v H)as[W HW];exists W;
 eapply flatten_realized;[reflexivity|intros i;reflexivity|exact HW].
Qed.
End ArithmeticTraceDeductions.
Print Assumptions ArithmeticTraceDeductions.flatten_soundness.
Print Assumptions ArithmeticTraceDeductions.flatten_standard_exact.
