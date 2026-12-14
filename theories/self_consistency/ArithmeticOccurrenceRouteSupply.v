(** Allocate the shared origin table once, with room for original typed
    fields, both operational observers, and every action through the chosen
    horizon. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRouteSupply.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation storage:=ArithmeticOccurrenceRouteBudget.storage.
Local Abbreviation tables:=ArithmeticOccurrenceRoutes.tables.
Definition size S W V U:=Add S (Add W (Add V U)).
Definition layout S H W R V C U P Z (i:nat):=match i with 0=>storage (size S W V U) H W|1=>Z|2=>R|3=>W|4=>C|5=>V|6=>P|_=>U end.
Lemma storage_ren z H W f:rn f (storage z H W)=storage (rn f z)(rn f H)(rn f W).
Proof. unfold storage,ArithmeticOccurrenceRouteBudget.whole,ArithmeticOccurrenceRoutes.query,ArithmeticOccurrenceRouteBudget.cells,ArithmeticOccurrenceRouteBudget.width,ArithmeticOccurrenceRoutes.code;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];repeat rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Theorem allocate G S H W R V C U P X
 (go:forall K f Z,ext G K f->let p:=layout (rn f S)(rn f H)(rn f W)(rn f R)(rn f V)(rn f C)(rn f U)(rn f P) Z in let z:=size (rn f S)(rn f W)(rn f V)(rn f U) in
 derives K (tables p)->derives K (ArithmeticOccurrenceRouteBudget.reserve p z (rn f H))->derives K (Le (rn f S) z)->derives K (Le (p 3) z)->derives K (Le (p 5) z)->derives K (Le (p 7) z)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticOccurrenceRoutes.exists_model G (storage (size S W V U) H W) R (Succ W) C (Succ V) P (Succ U))|];eapply (go _ Datatypes.S (Var 0)(ArithmeticSourceModelWitnesses.under_binder G _));cbv zeta.
 - match goal with |-derives (?F::?J) _=>pose proof (and_right _ _ _ (here J F)) as m end;unfold shift_term in m;rewrite storage_ren in m;exact m.
 - apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply (transitive _ _ (Add (shift_term W)(Add (shift_term V)(shift_term U))));[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply (transitive _ _ (Add (shift_term V)(shift_term U)));[apply ArithmeticAdditionCancellation.extend_right|];eapply (transitive _ _ (Add (shift_term W)(Add (shift_term V)(shift_term U))));apply ArithmeticDigitBounds.extend_left.
 - eapply (transitive _ _ (Add (shift_term V)(shift_term U)));[apply ArithmeticDigitBounds.extend_left|];eapply (transitive _ _ (Add (shift_term W)(Add (shift_term V)(shift_term U))));apply ArithmeticDigitBounds.extend_left.
Qed.
End ArithmeticOccurrenceRouteSupply.
Print Assumptions ArithmeticOccurrenceRouteSupply.allocate.
