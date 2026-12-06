(** One fixed constructor budget suffices for every cap instruction. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Export DegreeCaps.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition address i:=invoke Tree (fields i Var).
Lemma pay G B i a (bounds:Workspace.small G a B):derives G(Le(invoke Tree(fields i a))(Workspace.price B)).
Proof.
 assert(act:subst_term a(address i)=invoke Tree(fields i a)).
 { unfold address;rewrite ArithmeticCallSyntax.invoke_subst;destruct i;cbn [fields map];
   unfold SubjectTags.zero_sort,SubjectTags.grades;repeat first[rewrite ArithmeticTypedVariable.unary_subst|
   rewrite ArithmeticContextInsertionSyntax.binary_subst];reflexivity. }
 rewrite <-act;apply Workspace.pay;[destruct i;vm_compute;lia|exact bounds].
Qed.
Theorem funded G V W R D i a B (M:derives G(table V W R D))(bounds:Workspace.small G a B)
 (room:derives G(Le(Workspace.price B)V))
 (C:CostProgram.facts G V D(subtrees i a))(O:CostProgram.facts G W R(grades i a))(T:derives G(test i a)):
 derives G(fact D(Succ V)Tree(fields i a)).
Proof.
 eapply install;[exact M|intro j;eapply transitive;[apply bounds|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]]|
 exact C|exact O|exact T|eapply transitive;[apply pay,bounds|exact room]].
Qed.
Print Assumptions funded.
