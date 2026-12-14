(** One EA allocation of every observer used throughout a graded history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticRankedRedexProgram ArithmeticRankedLabelCeiling ArithmeticRankedOccurrenceInduction ArithmeticRankedUniformObserver ArithmeticStampCeilingCompaction ArithmeticStampGuardCompaction ArithmeticStampCopyLexicalWorkspace ArithmeticUniformStampObservers ArithmeticOffsetShiftEnvelopes ArithmeticSourceModelWitnesses.
Module ArithmeticUniformStampSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.model.
Local Abbreviation ceil:=ArithmeticRankedLabelCeiling.model.
Local Abbreviation size:=ArithmeticRankedUniformObserver.size.
Local Abbreviation cap:=ArithmeticStampCeilingCompaction.size.
Local Abbreviation guards:=ArithmeticStampGuardCompaction.size.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation slots:=ArithmeticUniformStampObservers.slots.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Definition ceiling G W X (go:forall K f C,ext G K f->derives K (ceil (rn f W) C)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticRankedLabelCeiling.exists_model G W)|];eapply (go _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G _));eapply and_right;apply here. Defined.
Definition result G B W top U X:=forall K f Z C R O E Q H,ext G K f->
 derives K (models (slots (rn f B) (rn f W) (rn f top) (rn f U) Z C R O E Q H))->derives K (rename_formula f X).
Definition finish G B W top U Z C X (M:derives G (raw W U (Succ W))) (K0:derives G (rank (size B W top) U (Succ W) Z))
 (MC:derives G (ceil (cap B (size B W top)) C)) (go:result G B W top U X):derives G X.
Proof.
 eapply (ArithmeticStampCopyLexicalWorkspace.allocate G (limit W) (guards (size B W top) W) X);intros K f R O E Q H v D L.
 rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in D,L;rewrite ArithmeticStampGuardCompaction.size_ren,ArithmeticRankedUniformObserver.size_rename in L.
 eapply (go K f (rn f Z) (rn f C) R O E Q H v).
 pose proof (v _ M) as m;rewrite ArithmeticCheckerFacts.model_rename in m.
 pose proof (v _ K0) as k;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankedUniformObserver.size_rename in k.
 pose proof (v _ MC) as c;rewrite ArithmeticRankedLabelCeiling.model_rename,ArithmeticStampCeilingCompaction.size_ren,ArithmeticRankedUniformObserver.size_rename in c.
 apply and_intro;[exact m|apply and_intro;[exact k|apply and_intro;[exact c|apply and_intro;assumption]]].
Qed.
Definition with_rank G B W top U Z X (M:derives G (raw W U (Succ W))) (K0:derives G (rank (size B W top) U (Succ W) Z)) (go:result G B W top U X):derives G X.
Proof.
 eapply (ceiling G (cap B (size B W top)) X);intros K f C v MC;rewrite ArithmeticStampCeilingCompaction.size_ren,ArithmeticRankedUniformObserver.size_rename in MC.
 pose proof (v _ M) as m;rewrite ArithmeticCheckerFacts.model_rename in m;pose proof (v _ K0) as k;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankedUniformObserver.size_rename in k.
 eapply (finish K (rn f B) (rn f W) (rn f top) (rn f U) (rn f Z) C _ m k MC);intros J h z c r o e q g w B0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in B0;exact (go J _ z c r o e q g (ArithmeticRankedOccurrenceInduction.compose G K J f h v w) B0).
Qed.
Theorem allocate G B W top U X (M:derives G (raw W U (Succ W))) (go:result G B W top U X):derives G X.
Proof.
 eapply (ArithmeticRankedUniformObserver.allocate G B W U top X);intros K f Z v paid K0.
 pose proof (v _ M) as m;rewrite ArithmeticCheckerFacts.model_rename in m.
 eapply (with_rank K (rn f B) (rn f W) (rn f top) (rn f U) Z _ m K0);intros J h z c r o e q g w B0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in B0;exact (go J _ z c r o e q g (ArithmeticRankedOccurrenceInduction.compose G K J f h v w) B0).
Qed.
End ArithmeticUniformStampSupply.
Print Assumptions ArithmeticUniformStampSupply.allocate.
