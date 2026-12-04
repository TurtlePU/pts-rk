(** Introduce the classifier's universe in the manuscript graph and use the
    decoded numerical grade in the parallel telescope. *)
From SourceInduction Require Export PacketRows.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFactTransport.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation old W R op xs:=(fact R (Succ W) op xs).
Definition registers (xs:list term) i:=nth i xs Zero.
Definition witness g:=TypingProgram.node CSort [g].
Definition judgment V H n D E g:=old V H ArithmeticCheckerProgram.Rule
 [n;D;E;witness g;TypingProgram.sort g;TypingProgram.sort(nc 0);Zero].
Definition telescope V H n D E:=old V H Children [n;D;E].
Definition request k:=EquationProgram.request (TypingProgram.head_row k Var).
Definition width k B:=ArithmeticTermTowerBounds.iterate (ArithmeticTermTowerBounds.height(request k)) B.
Lemma width_ren k B f:rename_term f (width k B)=width k (rename_term f B).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma within G k V B (paid:derives G(Le (width k B) V)):derives G(Le B V).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact paid]. Qed.
Lemma price G k a B V (fits:forall i,derives G(Le(a i)B))(paid:derives G(Le(width k B)V)):
 derives G(Le(subst_term a(request k))V).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound,fits|exact paid]. Qed.
Local Ltac leaf_bounds := intros [|[|[|[|[|i]]]]];cbn[registers nth];first[assumption|destruct i;apply zero].
Theorem sort_row G B V W R H n D E g gv (md:derives G(TypingProgram.model V R(Succ W)H))
 (tel:derives G(telescope V H n D E))(grade:derives G(old W R Natural[g;gv]))
 (nB:derives G(Le n B))(dB:derives G(Le D B))(eB:derives G(Le E B))
 (gB:derives G(Le g B))(vB:derives G(Le gv B))(paid:derives G(Le(width ax_sort B)V)):
 derives G(judgment V H n D E g).
Proof.
 pose(a:=registers[n;D;E;g;gv]).
 assert (bounds:forall i,derives G(Le(a i)B)) by (unfold a;leaf_bounds).
 eapply (TypingRows.install _ _ _ _ _ ax_sort a);[exact md| | | |apply eq_reflexivity|].
 - intros i _;eapply transitive;[apply bounds|exact(within _ _ _ _ paid)].
 - apply and_intro;[exact tel|apply eq_reflexivity].
 - apply and_intro;[exact grade|apply eq_reflexivity].
 - exact(price _ ax_sort a B V bounds paid).
Qed.
Theorem extend_row G B V W R H n D E A g gv er (md:derives G(TypingProgram.model V R(Succ W)H))
 (tel:derives G(telescope V H n D E))(grade:derives G(old W R Natural[g;gv]))
 (erase:derives G(old V H Code[n;A;er]))
 (bounds:forall i,derives G(Le(registers[n;D;E;A;g;gv;er]i)B))
 (paid:derives G(Le(width ctx_cons B)V)):
 derives G(telescope V H (Succ n)(TypingProgram.extend D A)(TypingProgram.extend E gv)).
Proof.
 pose(a:=registers[n;D;E;A;g;gv;er]).
 eapply (TypingRows.install _ _ _ _ _ ctx_cons a);[exact md| | | |apply eq_reflexivity|].
 - intros i _;eapply transitive;[apply bounds|exact(within _ _ _ _ paid)].
 - apply and_intro;[exact tel|apply and_intro;[exact erase|apply eq_reflexivity]].
 - apply and_intro;[exact grade|apply eq_reflexivity].
 - exact(price _ ctx_cons a B V bounds paid).
Qed.
Print Assumptions sort_row.
Print Assumptions extend_row.
