(** Pay for one operand shift on entering a binder from two consecutive
    sampled widths of a supplied tower. The samples contain only numbers. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticAdditionAssociativity ArithmeticMultiplicationOrder ArithmeticSourceWindowBudget
 ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticBoundedDigitSubstitution.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptArithmeticTyping Require Import TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Lemma block stride G z i:derives G(Le(ArithmeticTowerFixedIteration.advance stride(index stride z i))(index stride z(Succ i))).
Proof.
 eapply left_equality with(s:=Add(index stride z i)(ArithmeticTreeCodes.numeral stride));
 [apply ArithmeticEquality.symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply right_equality;[apply addition_right,symmetry,arithmetic,multiplication_successor|apply reflexive].
Qed.
Definition next stride G z i b F (validity:derives G(valid z))(end_at:derives G(Le(index stride z(Succ i))(top z)))
 (old:derives G(selected stride z i b))
 (go:forall J f b',moves G J f->derives J(Le b'(rn f(maximum z)))->derives J(selected stride(map_window(rn f)z)(Succ(rn f i))b')->
 derives J(Le(ArithmeticTermTowerBounds.iterate stride(rn f b))b')->derives J(rename_formula f F)):derives G F.
Proof.
 pose(node:=ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ validity end_at).
 eapply ex_elim;[exact(ArithmeticTowerRowSyntax.node_digits _ _ _ _ _ node)|].
 match goal with |-derives (?H::?C) _=>pose(v:=here C H);pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H)end.
 pose proof(mv _ validity)as good;rewrite valid_ren in good.
 pose proof(mv _ old)as prev;rewrite selected_ren in prev.
 pose proof(mv _ end_at)as last;cbn [rename_formula]in last;rewrite index_ren in last.
 match goal with |- derives ?J _ => assert(new:derives J (selected stride(map_window(rn S)z)(rn S(Succ i))(Var 0))) end.
 { unfold selected;rewrite <-index_ren;exact(and_right _ _ _ v). }
 apply(go _ S (Var 0) mv (and_left _ _ _ v) new).
 exact(ArithmeticSourceWindowBudget.repeated stride _ _ _ _ _ _ _ _ _ good(block _ _ _ _)last prev new).
Qed.
Print Assumptions next.
