(** Uniform substitution of an arbitrary erased operand into a written
    signed equation at any admissible cutoff, including beneath binders. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptObservationCost Require Import RowInduction Payment.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptSignedSubstitution Require Logical.
From ManuscriptConversionSigned Require Export Branch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Section Physical.
Variable replay:forall i,Branch.branch i.
Lemma input_data i G e (F:derives G(setup e))(old:Fold.head G e(output i Var))(raw:Fold.external G e i)
 (kids:Fold.children G e i)(prior:Fold.values G Request.pattern e(EquationProgram.child i Var)):data G e i Var.
Proof. constructor;[exact F|destruct i;exact old| |].
 - destruct i;cbn[EquationProgram.syntax];repeat first[apply eq_reflexivity|exact(raw 0 _ _ eq_refl)|exact(raw 1 _ _ eq_refl)|
 exact(raw 2 _ _ eq_refl)|exact(raw 3 _ _ eq_refl)|apply and_intro].
 - destruct i;intros [|[|j]] q occ;cbn[jobs nth_error]in occ;try discriminate;try(destruct j;discriminate);injection occ as <-;
   apply and_intro;first[exact(kids 0 _ _ eq_refl)|exact(kids 1 _ _ eq_refl)|
     let h:=fresh in first[pose proof(fst prior)as h;unfold Fold.value in h;cbn[fst snd]in h;rewrite Request.exact_at in h;exact h|
     pose proof(fst(snd prior))as h;unfold Fold.value in h;cbn[fst snd]in h;rewrite Request.exact_at in h;exact h]].
Qed.
Lemma cases:Fold.cases(setup Var)Request.pattern.
Proof. intros i G e F regs C O head ih;rewrite setup_sub in F.
 pose(D:=input_data i G e F head O C ih).
 assert(matrix:Fold.value Request.pattern e(output i Var)=Request.goal e(Write.tag i)(Var 0)(component i Var 1)(component i Var 2)(component i Var 3)).
 { destruct i;apply Request.exact_at. }
 rewrite matrix;apply Request.intro;intros J f mv n k u x y r h E A L R fees;rewrite !component_ren in L,R,fees.
 pose(a:=act(rn f)Var);pose(p:=act(rn f)e).
 eapply(Cost.peel J i a h _ (and_left _ _ _(and_right _ _ _ fees)));intros I g move j pred charge.
 rewrite Ticket.ren.
 pose proof(move _ A)as op;rewrite active_ren in op.
 pose proof(move _ L)as l;pose proof(move _ R)as v;unfold cut in l,v;rewrite fact_rename in l,v;cbn [map rename_term]in l,v;rewrite component_ren in l,v.
 pose proof(move _ fees)as receipt;rewrite Request.fees_ren,component_ren in receipt.
 exact(replay i I(act(rn g)p)(act(rn g)a)(rn g n)(rn g k)(rn g u)(rn g x)(rn g y)(rn g r)(rn g h)j
 (copied _ _ _ _ _ _ move(copied _ _ _ _ _ _ mv D))(move _ E)op l v receipt pred charge).
Qed.
Theorem from_rows G e b n k z d s t x y r h(F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t]))
 (A:derives G(active e n k z))(L:derives G(cut e k z s x))(R:derives G(cut e k z t y))(fees:derives G(Request.fees e z d r h)):derives G(Ticket.packet e b n x y r h).
Proof.
 pose proof(Fold.run G e b [Succ n;d;s;t] Request.pattern(setup Var)Request.small cases eq_refl(get _ _ six0 F)
 ltac:(rewrite setup_sub;exact F)old) as P;rewrite Request.exact_at in P.
 exact(Request.read G e b (Succ n)d s t n k z x y r h F P(Logical.depth_in _ _ _ _ _ F A)(eq_reflexivity _ _)A L R fees).
Qed.
End Physical.
Print Assumptions from_rows.
