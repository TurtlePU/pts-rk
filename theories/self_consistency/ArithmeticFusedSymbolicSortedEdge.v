(** A product projection moves to a particular domain or codomain. Source
    context and target context extend with the old and new annotation
    respectively. The source clock and the ReadN script both decrease. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSortedSite ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable.
Module ArithmeticFusedSymbolicSortedEdge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Definition link cod Q (s v:nat->term) old new:=And (Eq (s 0)(Succ(v 0)))(And (Eq (s 10)(v 10))(And (Le (Succ(v 8))(s 8))
 (if cod:bool then And (Eq (s 5)(pi old (v 5)))(And (Eq (s 9)(pi new (v 9)))(And (Eq (v 1)(Succ(s 1)))
 (And (Eq (v 2)(xt(s 2)old))(And (Eq (v 3)(Succ(s 3)))(And (fact(syntax_table Q)(Succ(syntax_bound Q)) Shift [Zero;s 4;v 4])
 (Eq (v 12)(xt(s 12)new)))))))
 else And (Eq (s 5)(pi(v 5)old))(And (Eq (s 9)(pi(v 9)new))(And (Eq (v 1)(s 1))(And (Eq (v 2)(s 2))(And (Eq (v 3)(s 3))
 (And (Eq (v 4)(s 4))(Eq (v 12)(s 12)))))))))).
Lemma link_ren c Q s v a b f:rename_formula f (link c Q s v a b)=link c (rename_parameters f Q)(ren f s)(ren f v)(rn f a)(rn f b).
Proof. destruct c;unfold link;cbn [rename_formula rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,?fact_rename;reflexivity. Qed.
Lemma link_sub c Q s v a b f:subst_formula f (link c Q s v a b)=link c (subst_parameters f Q)(sub f s)(sub f v)(subst_term f a)(subst_term f b).
Proof. destruct c;unfold link;cbn [subst_formula subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst,?fact_subst;reflexivity. Qed.
Lemma link_bounded c Q s v a b:bounded (link c Q s v a b).
Proof. destruct c;unfold link;repeat first [apply fact_bounded|apply bounded_and|constructor]. Qed.
End ArithmeticFusedSymbolicSortedEdge.
Print Assumptions ArithmeticFusedSymbolicSortedEdge.link_bounded.
