(** A single cost and the named raw substitution suffice at every edge.
    The count budget is fixed before the path. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticStandardProgram
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetReamount ArithmeticOffsetReadbackInput ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticTermTowerBounds
 ArithmeticStandardRecoveryCapacity ArithmeticFixedStandardReadback ArithmeticSubstitutionModelRecovery ArithmeticFusedPathAnnotation
 ArithmeticFusedIndexedApplicationSubstitution ArithmeticFusedIndexedApplicationCost ArithmeticFusedIndexedApplicationReplay ArithmeticFusedIndexedApplicationRead
 ArithmeticElementaryNaturalityResult ArithmeticGroundHornSyntax ArithmeticFormulaActions.
Module ArithmeticFusedIndexedApplicationSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Module P:=ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup.
Module S0:=ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.
Module R:=ArithmeticStandardRecoveryCapacity.ArithmeticStandardRecoveryCapacity.
Module B:=ArithmeticFixedStandardReadback.ArithmeticFixedStandardReadback.
Module S1:=ArithmeticFusedIndexedApplicationSubstitution.ArithmeticFusedIndexedApplicationSubstitution.
Module J:=ArithmeticFusedIndexedApplicationCost.ArithmeticFusedIndexedApplicationCost.
Module I:=ArithmeticFusedIndexedApplicationRead.ArithmeticFusedIndexedApplicationRead.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Local Abbreviation rs:=ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation low q op xs:=(fact (Q.src_original q) (Succ (Q.src_bound q)) op xs).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition width w c:=Add w (Add (rs w) c).
Definition room q w c:=And (Le (rs w) (Q.src_bound q)) (And (Le (S1.scope_size w) (Q.src_bound q))
 (And (Le (tower R.fixed_height (width w c)) (P.src_bound (Q.standards q)))
      (Le (tower B.fixed_height (width w c)) (Q.src_bound q)))).
Definition state q w c n u B V j s:=And (Le j c) (And (Le s (width w c))
 (And (low q Substitute [Zero;u;B;s]) (And (low q Scope [n;s]) (S0.source (Q.standards q) n s j V)))).
Lemma width_ren w c f:rename_term f (width w c)=width (rename_term f w) (rename_term f c).
Proof. unfold width;cbn [rename_term];rewrite ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Lemma width_sub w c f:subst_term f (width w c)=width (subst_term f w) (subst_term f c).
Proof. unfold width;cbn [subst_term];rewrite ArithmeticSubstitutionModelRecovery.size_subst;reflexivity. Qed.
Lemma state_ren q w c n u B V j s f:rename_formula f (state q w c n u B V j s)=
 state (Q.rename_parameters f q) (rename_term f w) (rename_term f c) (rename_term f n) (rename_term f u) (rename_term f B)
 (rename_term f V) (rename_term f j) (rename_term f s).
Proof. unfold state;cbn [rename_formula];rewrite width_ren,!fact_rename,S0.source_rename;reflexivity. Qed.
Lemma state_sub q w c n u B V j s f:subst_formula f (state q w c n u B V j s)=
 state (Q.subst_parameters f q) (subst_term f w) (subst_term f c) (subst_term f n) (subst_term f u) (subst_term f B)
 (subst_term f V) (subst_term f j) (subst_term f s).
Proof. unfold state;cbn [subst_formula];rewrite width_sub,!fact_subst,S0.source_subst;reflexivity. Qed.
Lemma state_bounded q w c n u B V j s:bounded (state q w c n u B V j s).
Proof. unfold state;repeat first [apply fact_bounded|apply S0.source_bounded|constructor]. Qed.
Definition price G w c:derives G (Le w (width w c)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition raw_price G w c:derives G (Le (rs w) (width w c)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition cost_price G w c:derives G (Le c (width w c)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition step G q w c X H T n k u B V j s u' B' V' s' (d:=Q.amount q) (n':=Add n d) (p:=Q.standards q)
 (m:derives G (ArithmeticTypingOffsetSetup.conditions q)) (money:derives G (room q w c))
 (small:derives G (model (rs w) X (Succ (rs w))))
 (heads:derives G (ArithmeticHeadPathProgram.model (P.src_bound p) (P.src_aux p) (Succ (P.src_bound p)) H))
 (std:derives G (ArithmeticStandardProgram.model (P.src_bound p) H (Succ (P.src_bound p)) T))
 (hk:derives G (Le k n)) (old:derives G (state q w c n u B V j s))
 (nu:derives G (A.normal q n u)) (nb:derives G (A.normal q (Succ n) B)) (nv:derives G (A.normal q n V))
 (ou:derives G (off q k d u u')) (ob:derives G (off q (Succ k) d B B')) (ov:derives G (off q k d V V'))
 (os:derives G (off q k d s s')) (bn:derives G (Le n' w)) (bu:derives G (Le u' w)) (bb:derives G (Le B' w)):
 derives G (state q w c n' u' B' V' j s').
Proof.
 pose proof (S1.step G q w X n k u B s u' B' s' m small ltac:(field money) ltac:(field money) hk
 ltac:(field old) ltac:(field old) (ArithmeticTypingOffsetCarrier.normal_subject _ _ _ _ m nu)
 (ArithmeticTypingOffsetCarrier.normal_subject _ _ _ _ m nb) ou ob os bn bu bb) as result.
 pose proof (transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ result)) (raw_price G w c)) as br.
 pose proof (transitive _ _ _ _ (and_left _ _ _ old) (cost_price G w c)) as bj.
 assert (sj:derives G (Le (R.limit n' s' j) (P.src_bound p))).
 { eapply transitive;[exact (R.tower_bound G _ n' s' j (transitive _ _ _ _ bn (price G w c)) br bj)|field money]. }
 apply and_intro;[field old|apply and_intro;[exact br|apply and_intro;[field result|apply and_intro;[field result|]]]].
 exact (J.edge_at G q H T n k d s j V s' V' m heads std hk (ArithmeticTypingOffsetSetup.amount_capacity _ _ m)
 (A.scope G q n V m nv) ltac:(field old) os ov sj).
Defined.
Definition terminal G q w c n u B V j s (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (money:derives G (room q w c)) (old:derives G (state q w c n u B V j s)) (depth:derives G (Le n w))
 (nv:derives G (A.normal q n V)):derives G (I.computed q n u B V).
Proof.
 pose proof (B.tower_bound G (width w c) n s j (transitive _ _ _ _ depth (price G w c))
 ltac:(field old) (transitive _ _ _ _ (and_left _ _ _ old) (cost_price G w c))) as bounds.
 assert (fit:derives G (Le (B.limit n s j) (Q.src_bound q))) by (eapply transitive;[exact bounds|field money]).
 eapply ArithmeticElementaryNaturalityResult.introduce with (a:=s).
 apply and_intro;[field old|apply and_intro;[field old|]].
 eapply ArithmeticFusedIndexedApplicationReplay.recover;[exact m|field old|field old|exact nv| |].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fit].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fit]].
Defined.
End ArithmeticFusedIndexedApplicationSquare.
Print Assumptions ArithmeticFusedIndexedApplicationSquare.step.
Print Assumptions ArithmeticFusedIndexedApplicationSquare.terminal.
