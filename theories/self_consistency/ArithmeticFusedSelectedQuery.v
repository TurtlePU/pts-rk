(** Both physical roles read one finite source table. Each lookup fixes
    the current depth, term, stamp, and both grades. The two fields holding
    the table and its scalar bound survive all calls of the same observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticRankedOccurrenceInduction ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticFiniteComprehension ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQuery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax.
Local Abbreviation fs:=(nat->term).
Definition code role n t l i j:=invoke Context [role;n;t;l;i;j].
Definition cell (p:fs) role n t l i j:=fact (p 29)(Succ(p 30)) Context [role;n;t;l;i;j].
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive cell
 (fun _ _ _ _ _ _ _=>fact_bounded _ _ _ _)
 (fun p q d n t l i j E=>ltac:(unfold cell;rewrite (E 29),(E 30);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold cell;rewrite fact_rename;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold cell;rewrite fact_subst;reflexivity)).
Definition store (p:fs) table capacity j:=match j with 29=>table|30=>capacity|_=>p j end.
Definition install G (p:fs) A d n t l i j (book:derives G(ArithmeticFiniteSets.realizes A (p 29)(Succ(p 30))))
 (space:derives G(Le (code d n t l i j)(p 30)))(source:derives G(inst (code d n t l i j) A)):
 derives G(cell p d n t l i j).
Proof.
 pose (bound:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ space).
 apply and_intro;[exact bound|eapply backward;[exact (ArithmeticFiniteSetActions.use_member _ _ _ _ _ book bound)|exact source]].
Defined.
Definition read G (p:fs) A d n t l i j (book:derives G(ArithmeticFiniteSets.realizes A (p 29)(Succ(p 30))))(R:derives G(cell p d n t l i j)):
 derives G(inst (code d n t l i j) A).
Proof. eapply forward;[exact (ArithmeticFiniteSetActions.use_member _ _ _ _ _ book (and_left _ _ _ R))|eapply and_right;exact R]. Defined.
End ArithmeticFusedSelectedQuery.
Print Assumptions ArithmeticFusedSelectedQuery.install.
