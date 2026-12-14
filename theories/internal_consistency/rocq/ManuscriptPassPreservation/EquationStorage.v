(** Store a concrete written equation instruction in the joint typing table.
    The bound on its exact address can pay for its fields in a later row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticTypedVariable
 ArithmeticContextInsertionSyntax ArithmeticOrderDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition address k a:=invoke(operation k)(fields k a).
Lemma cost k:ArithmeticTermTowerBounds.height(address k Var)<=256.
Proof. destruct k;repeat match goal with p:parent|-_=>destruct p end;vm_compute;lia. Qed.
Lemma at_registers k a:subst_term a(address k Var)=address k a.
Proof.
 unfold address;rewrite ArithmeticCallSyntax.invoke_subst;destruct k;
 repeat match goal with p:parent|-_=>destruct p end;cbn [fields map];
 repeat first [rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|
 rewrite ArithmeticCallSyntax.pair_subst|progress cbn [subst_term]];reflexivity.
Qed.
Definition written G V H b k a:=(
 derives G(fact H(Succ V)(operation k)(fields k a))*derives G(Le(address k a)b))%type.
Lemma store G V R m H b k a (M:derives G(TypingProgram.model V R m H))(S:Workspace.small G a b)
 (B:derives G(Le(Workspace.price b)V))
 (C:derives G(EquationRows.rows H(Succ V)(child k a)))
 (O:derives G(EquationRows.rows R m(syntax k a))):written G V H (Workspace.price b) k a.
Proof.
 assert(P:derives G(Le(address k a)(Workspace.price b)))by(rewrite <-at_registers;apply Workspace.pay;[apply cost|exact S]).
 split;[|exact P]. eapply TypingRows.equation;[exact M| |exact C|exact O|exact(transitive _ _ _ _ P B)].
 intros i _;eapply transitive;[apply S|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact B]].
Qed.
Definition field G V H b k a (P:written G V H b k a)i:derives G(Le(nth i(fields k a)Zero)b):=
 transitive _ _ _ _ (ArithmeticCallBounds.call_field G (operation k)(fields k a)i)(snd P).
