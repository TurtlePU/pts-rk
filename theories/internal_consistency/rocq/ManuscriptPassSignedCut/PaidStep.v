(** The same elementary envelope is used at every nested contextual edge.
    Its second argument is the actual original signed or contextual key. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticShiftEnvelopes
 ArithmeticCallSyntax ArithmeticFormulaActions ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingViews.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sh := shift_term.
Local Abbreviation rn := rename_term.
Definition funds := AgreementApplicationBudget.funded.
Definition cap := AgreementApplicationBudget.capacity.
Definition ticket op V H b key n x y :=
  BEx (cap b key) (And (funds (sh b) (sh key) (Var 0))
    (fact (sh H) (Succ (sh V)) op [sh n;Var 0;sh x;sh y])).
Lemma fund_ren b key d f : rename_formula f (funds b key d) = funds (rn f b) (rn f key) (rn f d).
Proof. unfold funds,AgreementApplicationBudget.funded,AgreementApplicationBudget.exponent_at,ArithmeticPairEnvelope.envelope;
  cbn [rename_formula rename_term];rewrite ArithmeticShiftEnvelopes.exponent_rename;cbn [rename_term];rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma cap_ren b key f : rn f (cap b key) = cap (rn f b) (rn f key).
Proof. unfold cap,AgreementApplicationBudget.capacity,AgreementApplicationBudget.exponent_at;cbn [rename_term];
  rewrite ArithmeticShiftEnvelopes.exponent_rename;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma ticket_ren op V H b key n x y f : rename_formula f (ticket op V H b key n x y) =
  ticket op (rn f V) (rn f H) (rn f b) (rn f key) (rn f n) (rn f x) (rn f y).
Proof. unfold ticket,BEx;cbn [rename_formula];rewrite fund_ren,fact_rename;cbn [map rename_term lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift,cap_ren;reflexivity. Qed.
Lemma put G op V H b key n x y d (bill:derives G (funds b key d))
 (row:derives G (fact H (Succ V) op [n;d;x;y])) : derives G (ticket op V H b key n x y).
Proof.
 apply (ex_intro _ _ d);unfold inst;cbn [subst_formula];unfold funds;rewrite AgreementApplicationBudget.funded_sub,fact_subst.
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply AgreementApplicationBudget.bound,bill|apply and_intro;assumption].
Qed.
Lemma read G op V H b key n x y Z (d:derives G (ticket op V H b key n x y))
 (use:forall J f p,moves G J f -> derives J (funds (rn f b) (rn f key) p) ->
  derives J (fact (rn f H) (Succ (rn f V)) op [rn f n;p;rn f x;rn f y]) -> derives J (rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact d|].
 match goal with |-derives (?F::?I) _ => pose (h:=and_right _ _ _ (here I F));
 exact (use _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G F) (and_left _ _ _ h) (and_right _ _ _ h)) end. Qed.
Print Assumptions put.
Print Assumptions read.
