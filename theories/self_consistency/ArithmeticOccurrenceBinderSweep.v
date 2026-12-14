(** Invert a genuine lifted pass on a lambda input, retaining both header
    grades and the actual annotation/body child edges at adjacent depths. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceBinderSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Ltac distinct E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Theorem children G p n A t l r j d u a Z (M:derives G (tables p))(E:derives G (seen p n (lam A t)(bind j d l r) u a))
 (go:forall K g y v b c,ext G K g->derives K (Eq (rn g u)(lam y v))->derives K (Eq (rn g a)(bind (rn g j)(rn g d)b c))->derives K (seen (rs g p)(rn g n)(rn g A)(rn g l)y b)->derives K (seen (rs g p)(Succ(rn g n))(rn g t)(rn g r)v c)->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticLiftedPassCases.invert G p n (lam A t)(bind j d l r) u a Z M E);intros K g m k s nn tt ll uu aa O;rewrite binary_rename in tt;unfold bind in ll;rewrite !ArithmeticCallSyntax.pair_rename in ll.
 destruct k as [[]|[]|[]|];try distinct tt.
 pose proof (ArithmeticPairDeductions.first _ _ _ _ _ ll) as hd;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ ll) as kids.
 eapply (go K g (s 7)(s 8)(s 9)(s 10) m);[apply symmetry;exact uu|eapply transitivity;[apply symmetry;exact aa|apply ArithmeticCallCongruence.pair_equal;[exact hd|apply eq_reflexivity]]|eapply ArithmeticFactTransport.transport;[|eapply and_left;exact O]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact O]].
 all: repeat first [split|exact tt|exact nn|apply successor;exact nn|apply eq_reflexivity|eapply binary_first;exact tt|eapply binary_second;exact tt|eapply ArithmeticPairDeductions.first;exact kids|eapply ArithmeticPairDeductions.second;exact kids|exact I].
Qed.
End ArithmeticOccurrenceBinderSweep.
Print Assumptions ArithmeticOccurrenceBinderSweep.children.
