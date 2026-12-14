(** Open both histories together, retaining their root and contractum data
    at the very same digit and in the very same seven allocated tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticNormalHistorySyntax ArithmeticWorkerBodyParallelRoot ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassBounds ArithmeticTypedSourceParallelResiduals ArithmeticParallelPassExistence ArithmeticTypedSourceReadbackReceipts
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticEquality ArithmeticDomainSyntax ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation.
Module ArithmeticSelectedSourceHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation result:=ArithmeticTypedSourceParallelResiduals.result.
Local Abbreviation pair:=ArithmeticTypedSourceParallelResiduals.certificate.
Local Abbreviation storage:=ArithmeticNormalHistorySyntax.storage.
Local Abbreviation slots:=ArithmeticParallelPassExistence.slots.
Local Abbreviation space:=ArithmeticParallelPassExistence.space.
Definition seen v (p:fs) n a t x r u L:=And (ArithmeticNormalHistorySyntax.history (runs v)(p 4) n (root a t x) u (Succ r) L)
 (next (share v p) n t x L r u).
Lemma seen_ren v p n a t x r u L f:rename_formula f (seen v p n a t x r u L)=seen (rn f v)(ren f p)(rn f n)(rn f a)(rn f t)(rn f x)(rn f r)(rn f u)(rn f L).
Proof. unfold seen;cbn [rename_formula];rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticParallelPassBounds.runs_rename,ArithmeticWorkerBodyParallelRoot.root_rename,ArithmeticTypedSourceParallelContractum.next_rename,ArithmeticTypedSourceReadbackReceipts.next_move;reflexivity. Qed.
Lemma seen_ext v (p q:fs) n a t x r u L (E:forall i,p i=q i):seen v p n a t x r u L=seen v q n a t x r u L.
Proof. unfold seen,share;rewrite (E 4),(E 1),(E 3),(E 2);reflexivity. Qed.
Local Opaque next ArithmeticNormalHistorySyntax.history root runs storage.
Lemma result_shape v p n a t x r:result v p n a t x r=exists_block 2 (storage (runs v))
 (seen (up 2 v)(ren (fun i=>2+i) p)(up 2 n)(up 2 a)(up 2 t)(up 2 x)(up 2 r)(Var 1)(Var 0)).
Proof. unfold result,seen,up;rewrite ArithmeticWorkerBodyParallelRoot.root_rename,ArithmeticTypedSourceReadbackReceipts.next_move;reflexivity. Qed.
Lemma result_ren v p n a t x r f:rename_formula f (result v p n a t x r)=result (rn f v)(ren f p)(rn f n)(rn f a)(rn f t)(rn f x)(rn f r).
Proof. rewrite !result_shape,block_rename,seen_ren,ArithmeticNormalHistorySyntax.storage_rename,ArithmeticParallelPassBounds.runs_rename,!up_rename.
 f_equal;apply seen_ext;intro i;apply up_rename. Qed.
Definition open_one G v p n a t x r B (R:derives G (result v p n a t x r))
 (go:forall J f u L,move G J f->derives J (seen (rn f v)(ren f p)(rn f n)(rn f a)(rn f t)(rn f x)(rn f r) u L)->derives J (rename_formula f B)):derives G B.
Proof. rewrite result_shape in R;eapply eliminate;[|exact R];unfold raise;eapply (go _ (fun i=>2+i) (Var 1)(Var 0));[apply ArithmeticFusedZeroFrameWitnesses.raised|apply here]. Defined.
Definition two G v p n a t C x r B (R:derives G (result v p n a t x r)) (S:derives G (result v p n a C x r))
 (go:forall J f u z L K,move G J f->derives J (seen (rn f v)(ren f p)(rn f n)(rn f a)(rn f t)(rn f x)(rn f r) u L)->
 derives J (seen (rn f v)(ren f p)(rn f n)(rn f a)(rn f C)(rn f x)(rn f r) z K)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply open_one;[exact R|];intros H f u L m h;pose proof (m _ S) as s;rewrite result_ren in s.
 eapply open_one;[exact s|];intros J g z K k y;pose proof (k _ h) as h1;rewrite seen_ren,!rename_term_comp in h1;rewrite !rename_term_comp in y.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply go.
 - intros A D;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (k _ (m _ D)).
 - eapply (eq_rect _ (derives J) h1);apply seen_ext;intro i;apply rename_term_comp.
 - eapply (eq_rect _ (derives J) y);apply seen_ext;intro i;apply rename_term_comp.
Defined.
Definition observers G v n a t C x r B (P:derives G (pair v n a t C x r))
 (go:forall J f p u z L K,move G J f->derives J (ready (rn f v) p)->
 derives J (seen (rn f v) p (rn f n)(rn f a)(rn f t)(rn f x)(rn f r) u L)->
 derives J (seen (rn f v) p (rn f n)(rn f a)(rn f C)(rn f x)(rn f r) z K)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply eliminate;[|exact P];unfold raise.
 match goal with |-derives (?A::?D) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 7 (space 7 v) G A) as m;pose proof (here D A) as h end.
 pose proof (and_left _ _ _ h) as rd;pose proof (and_right _ _ _ h) as hs.
 eapply two;[exact (and_left _ _ _ hs)|exact (and_right _ _ _ hs)|];intros J g u z L K k left right.
 unfold up in left,right;rewrite !rename_term_comp in left,right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (k _ rd) as rd';rewrite ArithmeticParallelPassBounds.ready_rename in rd';unfold up in rd';rewrite rename_term_comp in rd'.
 eapply go;[|exact rd'|exact left|exact right];intros F D;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (k _ (m _ D)).
Defined.
End ArithmeticSelectedSourceHistories.
Print Assumptions ArithmeticSelectedSourceHistories.observers.
