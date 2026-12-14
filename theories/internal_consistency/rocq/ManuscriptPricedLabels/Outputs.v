(** Discharge the seven deletion ledger fields from the two actual paired
    rows and the paid principal abstraction. The source of a variable's
    classifier is the abstraction's written family field. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedDeletion Require Ledger Leaves Allocated Rows.
From ManuscriptPricedLabels Require Budget Marks Subject.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation ht:=Budget.height.
Local Abbreviation rn:=rename_term.
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Definition principal (a:env) i j:=TypingProgram.node CAbstraction[i;j;a 3;a 6;a 8;a 5].
Lemma widen G t h (b:le G t(Q h)):le G t(Q(ht h)).
Proof. eapply transitive;[exact b|apply Double.mono,Budget.below]. Qed.
(** These are the individual physical fields exported by generation. *)
Theorem from_fields G W R V H L K a d h
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))
 (opkey:le G(a 10)(Q d))(bodykey:le G(a 5)(Q h))(family:le G(a 8)(Q h)):
 Ledger.inputs G a(ht d)(ht h).
Proof.
 pose(full:=Subject.bound G V R W H _ _ _ _ _ _ _ d(Models.six source)(and_left _ _ _ operand)opkey).
 pose(term:=Subject.bound G V R W H _ _ _ _ _ _ _ h(Models.six source)(and_left _ _ _ body)bodykey).
 constructor.
 - apply widen,opkey.
 - eapply transitive;[exact full|apply Double.mono,Budget.room].
 - exact(Marks.bound G L K _ _ d(Models.labels source)(and_right _ _ _ operand)opkey).
 - apply widen,bodykey.
 - eapply transitive;[exact term|apply Double.mono,Budget.room].
 - exact(Marks.bound G L K _ _ h(Models.labels source)(and_right _ _ _ body)bodykey).
 - apply widen,family.
Qed.
Theorem from_principal G W R V H L K a i j d h
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))
 (opkey:le G(a 10)(Q d))(lamkey:le G(principal a i j)(Q h)):
 Ledger.inputs G a(ht d)(ht h).
Proof. exact(from_fields G W R V H L K a d h source body operand opkey
 (Subject.slot _ _ _ _ 5 lamkey)(Subject.slot _ _ _ _ 4 lamkey)). Qed.
Definition charges(a:env)d h:=let ceiling:=Ledger.payload(ht d)(ht h)in
 And(Le(a 13)ceiling)(And(Le(a 14)ceiling)(Le(a 15)ceiling)).
Theorem from_cuts G W R V H L K CW CR a i j d h
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))
 (opkey:le G(a 10)(Q d))(lamkey:le G(principal a i j)(Q h)):
 derives G(charges a d h).
Proof.
 destruct(from_principal G W R V H L K a i j d h source body operand opkey lamkey)as [_ u v _ b l B].
 pose(rest:=and_right _ _ _ cuts).
 apply and_intro;[exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_left _ _ _ cuts)u b)|].
 apply and_intro;[exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_left _ _ _ rest)v l)|
 exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_right _ _ _ rest)u B)].
Qed.
(** The accepted flag-one link supplies the two physical cuts.
    Allocated.from_link constructs the dependent third cut and its output. *)
Theorem from_link G W R V H L K CW CR PW PH degree annotation k a tail i j d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(hit:derives G(DegreeProgram.link PW PH degree
 (TypingProgram.lam(a 3)(a 6))(TypingProgram.lam annotation(a 7))(a 11)(a 12)(a 13)(a 14)(Succ Zero)))
 (shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (opkey:le G(a 10)(Q d))(lamkey:le G(principal a i j)(Q h))
 (use:forall J f,moves G J f->forall p T S q,Rows.result J p(mapped(rn f)a)T(ht(rn f d))(ht(rn f h))S q->
 derives J(rename_formula f Z)):derives G Z.
Proof. exact(Allocated.from_link G W R V H L K CW CR PW PH degree annotation k a tail(ht d)(ht h)Z
 source body operand raw pass hit shape(from_principal _ _ _ _ _ _ _ _ _ _ _ _ source body operand opkey lamkey)use). Qed.
Print Assumptions from_fields.
Print Assumptions from_principal.
Print Assumptions from_cuts.
Print Assumptions from_link.
