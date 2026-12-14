(** Construct the certificate for a surviving variable in the outer telescope.
    Its written index and displayed type are fields of original checker rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
 ArithmeticTypedVariable ArithmeticOrderDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows HeadFacts GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariablePremises.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition room V W n D E g b := And (Le W b) (And (Le n b) (And (Le D b)
 (And (Le E b) (And (Le g b) (Le (Workspace.price b) V))))).
Lemma room_ren V W n D E g b f : rename_formula f (room V W n D E g b)=
 room (rename_term f V)(rename_term f W)(rename_term f n)(rename_term f D)(rename_term f E)(rename_term f g)(rename_term f b).
Proof. unfold room,Workspace.price;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in pick r].
Lemma construct G V H W R n D E i j T g b
 (M:derives G(TypingProgram.model V R (Succ W) H))
 (S:derives G(room V W n D E g b))
 (C:derives G(VariablePremises.wf V H n D E))
 (L:derives G(lookup V H E j g))
 (N:derives G(fact R(Succ W)Natural[i;j]))
 (F:derives G(fact R(Succ W)Lookup[D;j;T])):
 derives G(typed V H n D E (VariablePremises.proof_of i)(var i) T g).
Proof.
 pose(a:=fun z=>nth z [n;D;E;i;j;T;g] Zero).
 assert(small:Workspace.small G a b).
 { intros [|[|[|[|[|[|[|k]]]]]]];unfold a;cbn [nth];try solve [pick S].
   - eapply transitive;[exact(Workspace.field _ _ _ _ _ 0 N)|pick S].
   - eapply transitive;[exact(Workspace.field _ _ _ _ _ 1 N)|pick S].
   - eapply transitive;[exact(Workspace.field _ _ _ _ _ 2 F)|pick S].
   - destruct k;apply zero. }
 apply (TypingRows.install G V R (Succ W) H ax_var a M).
 - intros z _;eapply transitive;[apply small|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|pick S]].
 - apply and_intro;[exact C|apply and_intro;[exact L|apply eq_reflexivity]].
 - apply and_intro;[exact N|apply and_intro;[exact F|apply eq_reflexivity]].
 - apply eq_reflexivity.
 - pose(t:=invoke ArithmeticCheckerProgram.Rule [Var 0;Var 1;Var 2;node CVar [Var 3];var (Var 3);Var 5;Var 6]).
   pose proof(Workspace.pay G t a b ltac:(vm_compute;lia) small)as p.
   unfold t,node,var in p;rewrite ArithmeticCallSyntax.invoke_subst in p;cbn [map] in p;
   rewrite !ArithmeticTypedVariable.unary_subst,TypingRows.codes_sub in p.
   eapply transitive;[exact p|pick S].
Qed.
