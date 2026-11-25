(** The first round suffices at a generated beta with normal body and atomic
    argument. Every actual residual history, at any length and in any pass
    observer, ends at this original contractum. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyAtomicSyntax ArithmeticSourceModelWitnesses ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile ArithmeticTypedSourceParallelContractum ArithmeticParallelNormalEndpoint ArithmeticAtomicContractumObserver ArithmeticWorkerBodyParallelRoot.
Module ArithmeticAtomicRankedHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum.ArithmeticTypedSourceParallelContractum.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation chain q n t y l L:=(ArithmeticNormalHistorySyntax.history (q 0) (q 5) n t y l L).
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Definition settle G P q t n x y z r X (M:derives G (conditions P)) (V:derives G (frame q)) (H:derives G (normal P (Succ n) t)) (F:derives G (seen false P n x)) (U:derives G (contracted q t x y)) (L:derives G (prefix (q 0) (q 5) n y z r))
 (use:forall J f Q,ext G J f->derives J (conditions Q)->derives J (normal Q (rename_term f n) (rename_term f z))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticAtomicContractumObserver.fresh G P (q 2) (q 1) t n Zero x y);[exact M|eapply and_left;exact V|exact U|exact H|exact F|apply zero|].
 intros J f Q m mq fy;pose proof (m _ V) as vv;rewrite frame_rename in vv;pose proof (m _ L) as ll;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in ll.
 pose proof (ArithmeticParallelNormalEndpoint.from_normal J Q (ren f q) (rename_term f n) (rename_term f y) (rename_term f z) (rename_term f r) mq vv fy ll) as e.
 eapply (use J f Q m mq);eapply ArithmeticFactTransport.transport;[|exact fy];split;[apply eq_reflexivity|split;[apply symmetry;exact e|exact tt]].
Defined.
Definition observe G P q n t x L r z X (M:derives G (conditions P)) (V:derives G (frame q)) (H:derives G (normal P (Succ n) t)) (F:derives G (seen false P n x)) (N:derives G (next q n t x L r z))
 (use:forall J f Q,ext G J f->derives J (conditions Q)->derives J (normal Q (rename_term f n) (rename_term f z))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite conditions_rename in mm;pose proof (renaming _ _ S V) as vv;rewrite frame_rename in vv;pose proof (renaming _ _ S H) as hh;rewrite normal_rename in hh;pose proof (renaming _ _ S F) as ff;unfold seen in ff;rewrite fact_rename in ff.
 eapply ex_elim;[exact N|]. match goal with |-derives (?C::?G0) _=>pose proof (and_right _ _ _ (and_right _ _ _ (here G0 C))) as l end.
 eapply (settle _ (rename_parameters S P) (ren S q) (shift_term t) (shift_term n) (shift_term x) (Var 0) (shift_term z) (shift_term r));[apply under;exact mm|apply under;exact vv|apply under;exact hh|apply under;exact ff|eapply and_left;exact l|eapply and_right;exact l|].
 intros J f Q m mq outn;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use J (fun i=>f (S i)) Q);[intros A HA;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m _ (ArithmeticSourceModelWitnesses.under_binder G _ A HA))|exact mq|].
 unfold shift_term in outn;rewrite !ArithmeticEquality.rename_term_comp in outn;exact outn.
Defined.
Theorem history G P q n a t x z r L X (M:derives G (conditions P)) (V:derives G (frame q)) (A:derives G (normal P n a)) (H:derives G (normal P (Succ n) t)) (F:derives G (seen false P n x)) (FN:derives G (normal P n x)) (R:derives G (chain q n (root a t x) z (Succ r) L))
 (use:forall J f Q,ext G J f->derives J (conditions Q)->derives J (normal Q (rename_term f n) (rename_term f z))->derives J (rename_formula f X)):derives G X.
Proof. eapply (observe G P q n t x L r z);[exact M|exact V|exact H|exact F|exact (ArithmeticTypedSourceParallelContractum.history G P q n a t x z r L M V A H FN R)|exact use]. Qed.
Theorem first_is_final G P q n t x L r z (M:derives G (conditions P)) (V:derives G (frame q)) (H:derives G (normal P (Succ n) t)) (F:derives G (seen false P n x)) (N:derives G (next q n t x L r z)):derives G (contracted q t x z).
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite conditions_rename in mm;pose proof (renaming _ _ S V) as vv;rewrite frame_rename in vv;pose proof (renaming _ _ S H) as hh;rewrite normal_rename in hh;pose proof (renaming _ _ S F) as ff;unfold seen in ff;rewrite fact_rename in ff.
 eapply ex_elim;[exact N|]. match goal with |-derives (?C::?G0) _=>pose proof (and_right _ _ _ (and_right _ _ _ (here G0 C))) as l end.
 pose proof (and_left _ _ _ l) as u;pose proof (and_right _ _ _ l) as r0;unfold shift_formula;rewrite contracted_rename.
 eapply (ArithmeticAtomicContractumObserver.fresh _ (rename_parameters S P) (shift_term (q 2)) (shift_term (q 1)) (shift_term t) (shift_term n) Zero (shift_term x) (Var 0));[apply under;exact mm|eapply and_left;apply under;exact vv|exact u|apply under;exact hh|apply under;exact ff|apply zero|].
 intros J f Q m mq fy;pose proof (m _ u) as us;rewrite contracted_rename in us;pose proof (m _ (under _ _ _ vv)) as vm;rewrite frame_rename in vm;pose proof (m _ r0) as rr;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in rr.
 pose proof (ArithmeticParallelNormalEndpoint.from_normal J Q (ren f (ren S q)) (rename_term f (shift_term n)) (rename_term f (Var 0)) (rename_term f (shift_term z)) (rename_term f (shift_term r)) mq vm fy rr) as e.
 rewrite contracted_rename;eapply ArithmeticFactTransport.transport;[|exact us];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact e|exact tt]]]].
Qed.
End ArithmeticAtomicRankedHistories.
Print Assumptions ArithmeticAtomicRankedHistories.history.
Print Assumptions ArithmeticAtomicRankedHistories.first_is_final.
