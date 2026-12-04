(** Dependent substitution for an open body and an open operand. The
    original raw, typing and label tables and the two paired judgments
    are the only premises of the sentence. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachRaw Require Cuts Endpoint.
From ManuscriptReachSubstitution Require Inputs Output Generated.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Local Abbreviation raw_width W V L := (Endpoint.width V W L).
Lemma inclusion G W V L : derives G(Le W(raw_width W V L)).
Proof.
 destruct(Endpoint.old_sizes G V W L)as [[_ w]_].
 eapply transitive;[exact w|apply ArithmeticTermTowerBounds.increasing].
Qed.
Theorem construct G W R V H L K a (input:derives G(Inputs.assumptions W R V H L K a)):
 derives G(Output.result(raw_width W V L)V L a).
Proof.
 destruct(Inputs.read _ _ _ _ _ _ _ _ input)as [[src body]operand].
 eapply(Endpoint.from_pairs G V H W R L K (a 0)(a 1)(a 2)(a 3)(a 4)
   (a 5)(a 6)(a 7)(a 8)(a 9)(a 10)(a 11)(a 12)_
   (Models.raw src)(Models.six src)(Models.labels src)body operand).
 intros J f m P s h T raw cuts.
 rewrite Output.result_ren.
 pose(src':=Models.move _ _ _ _ _ _ _ _ _ m src).
 pose proof(Models.move_row _ _ _ _ _ _ _ _ m body)as b;rewrite Inputs.body_move in b.
 pose proof(Models.move_row _ _ _ _ _ _ _ _ m operand)as u.
 eapply(Generated.from_results J _ _ _ _ _ _ _ P(act f a)s h T src' b u).
 - exact(m _ (inclusion G W V L)).
 - exact raw.
 - exact cuts.
Qed.

Definition inference(e:env) :=
 let a:=fun i=>e(6+i) in
 Imp(Inputs.assumptions(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)a)
    (Output.result(raw_width(e 0)(e 2)(e 4))(e 2)(e 4)a).
Definition sentence := ArithmeticQuantifierBlocks.alls 19(inference Var).
Theorem matrix e : bounded(inference e).
Proof. apply bounded_imp;[apply Inputs.bounded_assumptions|apply Output.bounded_result]. Qed.
Theorem universal : derives [] sentence.
Proof. do 19 apply all_intro;apply imp_intro;exact(construct _ (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(fun i=>Var(6+i))(here _ _)). Qed.
Print Assumptions construct.
Print Assumptions matrix.
Print Assumptions universal.
