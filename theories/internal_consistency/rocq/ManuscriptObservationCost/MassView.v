(** Read both child masses of a formed pair and the numerical result field
    of a leaf in the current cost table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions.
From ManuscriptObservationCost Require Export Formation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition bottom b:=if b:bool then atom NZero else atom GEmpty.
Lemma leaf_mass G U K b p (M:derives G(CostProgram.model U K))(P:derives G(ask K U(fm b(bottom b)p))):
 derives G(Eq(floor b)p).
Proof.
 eapply(inspect G U Zero Zero K false true b [bottom b;p] _ M P);intros i inc J f move F C.
 destruct b,i;cbn [group In] in inc;try solve[exfalso;intuition discriminate];
 first[exact(F 1)|apply false_elim;first[exact(ArithmeticTreeDeductions.pair_small J (Var 0)(Var 1)(tag_number NZero) ltac:(vm_compute;lia) (F 0))|exact(ArithmeticTreeDeductions.pair_small J (Var 0)(Var 1)(tag_number GEmpty) ltac:(vm_compute;lia) (F 0))]].
Qed.
Lemma mass_pair G U K b x y p Z (M:derives G(CostProgram.model U K))
 (P:derives G(ask K U(fm b(pair_term x y)p)))
 (use:forall J f u v,mv G J f->derives J(ask(rn f K)(rn f U)(fm(negb b)(rn f x)u))->
 derives J(ask(rn f K)(rn f U)(fm b(rn f y)v))->derives J(Eq(joined b u v)(rn f p))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(inspect G U Zero Zero K false true b [pair_term x y;p] Z M P);intros i inc J f move F C.
 destruct b,i;cbn [group In] in inc;try solve[exfalso;intuition discriminate];
 try solve[apply false_elim;first[exact(ArithmeticTreeDeductions.pair_small J (rn f x)(rn f y)(tag_number NZero) ltac:(vm_compute;lia)(ArithmeticEquality.symmetry _ _ _ (F 0)))|exact(ArithmeticTreeDeductions.pair_small J (rn f x)(rn f y)(tag_number GEmpty) ltac:(vm_compute;lia)(ArithmeticEquality.symmetry _ _ _ (F 0)))]];
 apply(use J f (Var 2)(Var 3) move);try exact(F 1);
 first[eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 2]);[split;[apply(ArithmeticPairDeductions.first _ _ _ _ _ (F 0))|split;[apply eq_reflexivity|exact tt]]|exact(C 0 _ _ eq_refl)]|
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 3]);[split;[apply(ArithmeticPairDeductions.second _ _ _ _ _ (F 0))|split;[apply eq_reflexivity|exact tt]]|exact(C 1 _ _ eq_refl)]].
Qed.
Lemma price_equal G V K b q d u v (E:derives G(Eq u v))(P:derives G(weight V K b q d u)):derives G(weight V K b q d v).
Proof. pose proof(eq_subst G u v(weight(shift_term V)(shift_term K)b(shift_term q)(shift_term d)(Var 0))) as F;
 unfold inst in F;rewrite !weight_sub,!instantiate_shift_term in F;exact(F E P). Qed.
