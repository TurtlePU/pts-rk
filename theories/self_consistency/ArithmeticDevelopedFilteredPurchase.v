(** Choose the finite union at the three component bounds. Subsequent
    deductions can work in an arbitrary extended context. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFiniteSetActions
 ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedQueryFilter ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedFilteredPurchase.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation book:=ArithmeticDevelopedQueryFilter.book. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition buy G D V R Z X(go:forall J f T,ext G J f->derives J(Le T(cap(Succ(code(rn f D)(rn f D)(rn f D)))))->derives J(book(rn f D)(rn f V)(rn f R)(rn f Z)T)->derives J(rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact(ArithmeticDevelopedQueryFilter.fresh G D V R Z)|].
 eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder| |eapply and_right;apply here].
 rewrite <-ArithmeticFusedOccurrenceCopyTree.key_ren;eapply and_left;apply here.
Defined.
End ArithmeticDevelopedFilteredPurchase.
