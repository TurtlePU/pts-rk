(** Assemble the equality packet from the two small normal endpoints in
    the destination. Their identity readbacks are constructed internally. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning ArithmeticTypedSourcePackets ArithmeticTypedSourceImages ArithmeticTypedSourceApplicationReadback
 ArithmeticTypedSourceGradeCertificate ArithmeticSourceEqualityPackets ArithmeticTypedSourceEqualityReadback ArithmeticTypedSourceNormalizationClosure ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticQuoteEnvelopes ArithmeticFusedZeroBinderPrice ArithmeticGreedyLocalPrice.
Module ArithmeticSourceTypedEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation one:=ArithmeticFusedZeroBinderPrice.one.
Local Abbreviation quote:=ArithmeticFusedDomainQuotation.capacity.
Local Opaque iterate.
Lemma quote_sub t f:subst_term f (quote t)=quote (subst_term f t).
Proof. unfold quote;rewrite ArithmeticQuoteEnvelopes.limit_subst,ArithmeticGreedyLocalPrice.small_sub;reflexivity. Qed.
Lemma quote_height:height (quote (Var 0))=107. Proof. vm_compute;reflexivity. Qed.
Lemma scope_height:height (ArithmeticPolynomialWorkerScope.capacity (Var 0))=83. Proof. vm_compute;reflexivity. Qed.
Definition typed P n D u z g:=And (typing P n D u z) (And (normal P n u) (And (typing P n D z (ArithmeticTypedSourcePackets.sort g)) (normal P n z))).
Lemma typed_ren P n D u z g f:rename_formula f (typed P n D u z g)=typed (rename_parameters f P) (rename_term f n)(rename_term f D)(rename_term f u)(rename_term f z)(rename_term f g).
Proof. unfold typed,ArithmeticTypedSourcePackets.sort;cbn [rename_formula];rewrite !typing_rename,!normal_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Theorem conclude G Z v n D t t' s u z g k (M:derives G (conditions Z))
 (S:derives G (Le (iterate 1356 v) (syntax_bound Z))) (N:derives G (Le (iterate 1356 v) (normal_bound Z)))
 (BN:derives G (Le n v)) (BU:derives G (Le u (iterate 301 v))) (BZ:derives G (Le z (iterate 301 v)))
 (KV:derives G (ArithmeticTypedSourcePackets.nat_value Z g k)) (A:derives G (And (readable Z n t u) (readable Z n t' u)))
 (C:derives G (readable Z n s z)) (T:derives G (typed Z n D u z g)):derives G (And (ArithmeticSourceEqualityPackets.equality Z n D t t' s) (ArithmeticTypedSourceGradeCertificate.grade Z n D s k)).
Proof.
 pose proof (and_left _ _ _ A) as left;pose proof (and_right _ _ _ A) as right.
 assert (scope:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (iterate 301 v)) (syntax_bound Z))).
 { eapply transitive with (t:=iterate (83+301) v);[rewrite iterate_add;apply (one _ _ ArithmeticPolynomialWorkerScope.capacity_subst scope_height),reflexive|eapply transitive;[apply (height_monotone (83+301) 1356);lia|exact S]]. }
 assert (reading:derives G (Le (quote (iterate 301 v)) (normal_bound Z))).
 { eapply transitive with (t:=iterate (107+301) v);[rewrite iterate_add;apply (one _ _ quote_sub quote_height),reflexive|eapply transitive;[apply (height_monotone (107+301) 1356);lia|exact N]]. }
 assert (depth:derives G (Le n (iterate 301 v))) by (eapply transitive;[exact BN|apply increasing]).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ T))) as tz;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ T))) as nz.
 apply and_intro.
 - eapply (ArithmeticTypedSourceEqualityReadback.same_output _ _ _ _ _ _ _ u);[exact M| |exact left|exact right].
   eapply (ArithmeticTypedSourceNormalizationClosure.close _ _ (iterate 301 v) _ _ _ _ u z g k);[exact M|exact scope|exact reading|exact depth|exact BU|exact BZ|exact KV|exact left|exact C|eapply and_left;exact T|eapply and_left;eapply and_right;exact T|exact tz|exact nz].
 - exact (ArithmeticTypedSourceGradeCertificate.quoted G Z (iterate 301 v) n D s z g k k M KV (reflexive _ _) C tz nz scope reading depth BZ).
Qed.
End ArithmeticSourceTypedEndpoint.
Print Assumptions ArithmeticSourceTypedEndpoint.conclude.
