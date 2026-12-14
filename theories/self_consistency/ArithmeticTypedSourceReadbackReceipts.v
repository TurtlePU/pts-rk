(** Preserve the two selected histories. A normality observation at either
    of their actual endpoints supplies a bounded destination receipt there. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticFusedZeroFrameWitnesses
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceParallelEntries
 ArithmeticTypedSourceParallelResiduals ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticParallelPassExistence ArithmeticParallelRoundStep ArithmeticParallelRoundSyntax ArithmeticWorkerBodyParallelRoot ArithmeticNormalHistorySyntax
 ArithmeticGreedyDestinationReceipt ArithmeticTermTowerBounds ArithmeticTypedModelSyntax ArithmeticOrderDeductions.
Module ArithmeticTypedSourceReadbackReceipts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation parts:=ArithmeticTypedSourceParallelEntries.parts.
Local Abbreviation slots:=ArithmeticParallelPassExistence.slots.
Local Abbreviation space:=ArithmeticParallelPassExistence.space.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation setup:=ArithmeticParallelRoundStep.setup.
Local Abbreviation history:=ArithmeticParallelRoundSyntax.history.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation receipt:=ArithmeticGreedyDestinationReceipt.receipt.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition priced P N Z v:=And (conditions P) (And (conditions N) (And (conditions Z) (And (Le (syntax_bound P) v)
 (And (Le (normal_bound P) v) (And (Le (it 1100 v) (syntax_bound Z)) (Le (it 1100 v) (normal_bound Z))))))).
Lemma priced_ren P N Z v f:rename_formula f (priced P N Z v)=priced (rename_parameters f P) (rename_parameters f N) (rename_parameters f Z) (rename_term f v).
Proof. unfold priced;cbn [rename_formula];rewrite !conditions_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition witnessed v p N Z n a t x r:=exists_block 2 (ArithmeticNormalHistorySyntax.storage (runs v))
 (let f:=fun i=>2+i in And
 (And (history (ArithmeticParallelRoundSyntax.up_fields 2 (setup Zero v Zero Zero n p)) (up 2 (root a t x)) (Var 1) (Succ(up 2 r)) (Var 0))
 (next (ren f (share v p)) (up 2 n) (up 2 t) (up 2 x) (Var 0) (up 2 r) (Var 1)))
 (Imp (normal (rename_parameters f N) (up 2 n) (Var 1)) (receipt (rename_parameters f Z) (up 2 n) (up 2 t) (up 2 x) (Var 1)))).
Definition pair v N Z n a t C x r:=exists_block 7 (space 7 v)
 (let p:=slots (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) in let lift:=rename_parameters (fun i=>7+i) in
 And (ready (up 7 v) p) (And (witnessed (up 7 v) p (lift N) (lift Z) (up 7 n) (up 7 a) (up 7 t) (up 7 x) (up 7 r))
 (witnessed (up 7 v) p (lift N) (lift Z) (up 7 n) (up 7 a) (up 7 C) (up 7 x) (up 7 r)))).
Lemma next_move f v p n t x L r u:next (ren f (share v p)) n t x L r u=next (share (rename_term f v) (ren f p)) n t x L r u.
Proof. unfold next,ArithmeticTypedSourceParallelContractum.next_value,ArithmeticParallelPassViewSyntax.contracted,ren,share.
 cbn [nth];rewrite ArithmeticParallelPassBounds.runs_rename,ArithmeticParallelPassBounds.raw_rename;reflexivity. Qed.
Definition enrich G P N Z v p n a t x r (K:derives G (priced P N Z v)) (M:derives G (ready v p))
 (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x))
 (H:derives G (ArithmeticTypedSourceParallelResiduals.result v p n a t x r)):derives G (witnessed v p N Z n a t x r).
Proof.
 unfold ArithmeticTypedSourceParallelResiduals.result in H;unfold witnessed.
 lazymatch type of H with derives _ (exists_block 2 ?V ?A)=>refine (ArithmeticBoundedBlockMapping.map_block 2 V G A _ _ H) end.
 apply and_intro;[apply here|apply imp_intro].
 match goal with |-derives (?F::?A::?C) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticNormalHistorySyntax.storage (runs v)) G A) as m;
 assert (h:move G (F::A::C) (fun i=>2+i)) by (intros B d;apply under;apply m;exact d);pose proof (under _ F _ (here C A)) as run end.
 set (f:=fun i=>2+i);pose proof (h _ K) as cost;rewrite priced_ren in cost;pose proof (and_right _ _ _ run) as d.
 refine (ArithmeticTypedSourceReadbackWindow.accept _ (rename_parameters f P) (rename_parameters f N) (rename_parameters f Z) (up 2 v) (ren f p)
 (up 2 n) (up 2 t) (up 2 x) (Var 1) (up 2 r) (Var 0) _ _ _ _ _ _ _ _ _ _ _ _).
 - eapply and_left;exact cost.
 - eapply and_left;eapply and_right;exact cost.
 - eapply and_left;do 2 eapply and_right;exact cost.
 - carry h M ArithmeticParallelPassBounds.ready_rename.
 - eapply and_left;do 3 eapply and_right;exact cost.
 - eapply and_left;do 4 eapply and_right;exact cost.
 - eapply and_left;do 5 eapply and_right;exact cost.
 - do 6 eapply and_right;exact cost.
 - carry h T normal_rename.
 - carry h X normal_rename.
 - apply here.
 - exact (eq_rect _ (derives _) d _ (next_move f v p (up 2 n) (up 2 t) (up 2 x) (Var 0) (up 2 r) (Var 1))).
Defined.
Theorem refine G P N Z v n a t C x r (K:derives G (priced P N Z v)) (F:derives G (parts P n a t C x))
 (H:derives G (ArithmeticTypedSourceParallelResiduals.certificate v n a t C x r)):derives G (pair v N Z n a t C x r).
Proof.
 unfold ArithmeticTypedSourceParallelResiduals.certificate in H;unfold pair.
 lazymatch type of H with derives _ (exists_block 7 ?V ?A)=>refine (ArithmeticBoundedBlockMapping.map_block 7 V G A _ _ H) end.
 match goal with |-derives (?A::?C0) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 7 (space 7 v) G A) as m;pose proof (here C0 A) as h end.
 pose proof (m _ K) as cost;rewrite priced_ren in cost;pose proof (m _ F) as nf;rewrite ArithmeticTypedSourceParallelEntries.parts_rename in nf.
 apply and_intro;[get h|apply and_intro];(eapply enrich;[exact cost|get h|get nf|get nf|get h]).
Qed.
End ArithmeticTypedSourceReadbackReceipts.
Print Assumptions ArithmeticTypedSourceReadbackReceipts.refine.
