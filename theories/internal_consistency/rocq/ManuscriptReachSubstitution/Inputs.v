(** Thirteen input fields describe the two open judgments. Both carry the
    label read from their own physical typing certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticHornModelSubstitution
 ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachComputation Require Computation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition output (a:env) := Layout.data(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)
 (a 6)(a 7)(a 8)(a 9)(a 10)(a 11)(a 12).
Definition assumptions W R V H L K a := And(RawViews.old W R)
 (And(TypingProgram.model V R(Succ W)H)(And(CertificateLabels.model L K)
 (And(Models.row V H L K(Computation.body_fields a))(Models.row V H L K(Computation.operand_fields a))))).
Lemma read G W R V H L K a (input:derives G(assumptions W R V H L K a)):
 (Models.models G W R V H L K * derives G(Models.row V H L K(Computation.body_fields a)) *
  derives G(Models.row V H L K(Computation.operand_fields a)))%type.
Proof.
 pose(rr:=and_right _ _ _ input). pose(rl:=and_right _ _ _ rr).
 pose(terms:=and_right _ _ _ rl).
 exact((Models.Build_models _ _ _ _ _ _ _ (and_left _ _ _ input)(and_left _ _ _ rr)
   (and_left _ _ _ rl),and_left _ _ _ terms),and_right _ _ _ terms).
Qed.
Lemma bounded_assumptions W R V H L K a:bounded(assumptions W R V H L K a).
Proof.
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 do 2 (apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,
   ArithmeticRelativeHornSyntax.operator_bounded|]).
 apply bounded_and;apply bounded_and;apply fact_bounded.
Qed.
Lemma body_move V H L K a f :
 Models.row V H L K(act f(Computation.body_fields a))=Models.row V H L K(Computation.body_fields(act f a)).
Proof.
 unfold Models.row,Computation.body_fields,mapped;cbn [nth];unfold TypingProgram.extend;
 rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
