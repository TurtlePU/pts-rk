(** Uniform substitution of an arbitrary erased operand into a written
    signed equation at any admissible cutoff, including beneath binders. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptObservationCost Require Import RowInduction Payment.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptSignedSubstitution Require Export Congruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Section Physical.
Variable contraction:branch EquationProgram.contract.
Lemma replay i:branch i.
Proof. destruct i;first[exact contraction|apply left_case|apply right_case|apply reflexive_case|apply reduce_case|apply sym_case|apply trans_case]. Qed.
Lemma input_data i G e (F:derives G(setup e))(old:Fold.head G e(output i Var))(raw:Fold.external G e i)
 (kids:Fold.children G e i)(prior:Fold.values G Spec.pattern e(EquationProgram.child i Var)):data G e i Var.
Proof. constructor;[exact F|destruct i;exact old| |].
 - destruct i;cbn[EquationProgram.syntax];repeat first[apply eq_reflexivity|exact(raw 0 _ _ eq_refl)|exact(raw 1 _ _ eq_refl)|
 exact(raw 2 _ _ eq_refl)|exact(raw 3 _ _ eq_refl)|apply and_intro].
 - destruct i;intros [|[|j]] q occ;cbn[jobs nth_error]in occ;try discriminate;try(destruct j;discriminate);injection occ as <-;
   apply and_intro;first[exact(kids 0 _ _ eq_refl)|exact(kids 1 _ _ eq_refl)|
     let h:=fresh in first[pose proof(fst prior)as h;unfold Fold.value in h;cbn[fst snd]in h;rewrite exact_at in h;exact h|
     pose proof(fst(snd prior))as h;unfold Fold.value in h;cbn[fst snd]in h;rewrite exact_at in h;exact h]].
Qed.
Lemma cases:Fold.cases(setup Var)Spec.pattern.
Proof. intros i G e F regs C O head I;rewrite setup_sub in F.
 pose(D:=input_data i G e F head O C I).
 assert(matrix:Fold.value Spec.pattern e(output i Var)=Spec.goal e(Write.tag i)(Var 0)(component i Var 1)(component i Var 2)(component i Var 3)).
 { destruct i;apply exact_at. }
 rewrite matrix;apply Spec.intro;intros J f mv n k u x y E A L R;rewrite !component_ren in L,R|-*.
 exact(replay i J(act(rn f)e)(act(rn f)Var)n k u x y(copied _ _ _ _ _ _ mv D)E A L R).
Qed.
Theorem from_rows G e b n k z d s t x y(F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t]))
 (A:derives G(active e n k z))(L:derives G(cut e k z s x))(R:derives G(cut e k z t y)):derives G(answer e b n d x y).
Proof.
 pose proof(Fold.run G e b [Succ n;d;s;t] Spec.pattern(setup Var)Spec.small cases eq_refl(get _ _ six0 F)
 ltac:(rewrite setup_sub;exact F)old) as P;rewrite exact_at in P.
 exact(Spec.read _ _ _ _ _ _ _ _ _ _ _ _ P(depth_in _ _ _ _ _ F A)(eq_reflexivity _ _)A L R).
Qed.
End Physical.
Print Assumptions from_rows.
