(** The actual selected body and codomain residues come with their original
    substitution facts and the remaining sweeps to the same endpoints. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFormulaActions ArithmeticDomainSyntax
 ArithmeticWorkerBodyParallelRoot ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticParallelRoundStep ArithmeticParallelRoundSyntax
 ArithmeticParallelPassExistence ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelContractum
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationReserve
 ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBinderPackets ArithmeticSourceBetaChildren
 ArithmeticSourceBetaWindow ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticTypedSourceBetaDispatch
 ArithmeticTypedSourceImages ArithmeticSourceEqualityPackets ArithmeticTypedSourceApplicationRules.
Module ArithmeticTypedSourceParallelResiduals.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation parts:=ArithmeticTypedSourceParallelEntries.parts.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation setup:=ArithmeticParallelRoundStep.setup.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation trace:=ArithmeticParallelRoundSyntax.trace.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation slots:=ArithmeticParallelPassExistence.slots.
Local Abbreviation space:=ArithmeticParallelPassExistence.space.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Definition result M (p:fs) n a t x r:=exists_block 2 (ArithmeticNormalHistorySyntax.storage (runs M))
 (And (ArithmeticParallelRoundSyntax.history (ArithmeticParallelRoundSyntax.up_fields 2 (setup Zero M Zero Zero n p)) (up 2 (root a t x)) (Var 1) (Succ (up 2 r)) (Var 0))
 (ArithmeticTypedSourceParallelContractum.next (ren (fun i=>2+i) (shared M p)) (up 2 n) (up 2 t) (up 2 x) (Var 0) (up 2 r) (Var 1))).
Definition enrich G P h M b T n p a t x r (MP:derives G (conditions P)) (R:derives G (ready M p))
 (NA:derives G (normal P n a)) (NT:derives G (normal P (Succ n) t)) (NX:derives G (normal P n x))
 (H:derives G (trace (setup h M b T n p) (root a t x) (Succ r))):derives G (result M p n a t x r).
Proof.
 pose (v:=ArithmeticNormalHistorySyntax.storage (runs M)).
 pose proof (push 2 v G _ MP) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 v G _ (ArithmeticTypedSourceParallelContractum.shared_model G M p R)) as rr;unfold raise in rr;rewrite ArithmeticParallelPassObservation.frame_rename in rr.
 pose proof (push 2 v G _ NA) as aa;unfold raise in aa;rewrite normal_rename in aa.
 pose proof (push 2 v G _ NT) as tt;unfold raise in tt;rewrite normal_rename in tt.
 pose proof (push 2 v G _ NX) as xx;unfold raise in xx;rewrite normal_rename in xx.
 unfold trace in H;unfold result;lazymatch type of H with derives _ (exists_block 2 ?V ?A)=>refine (ArithmeticBoundedBlockMapping.map_block 2 V G A _ _ H) end;apply and_intro;[apply here|].
 apply (ArithmeticTypedSourceParallelContractum.history _ (rename_parameters (fun i=>2+i) P) _ _ (up 2 a));[apply under;exact mm|apply under;exact rr|apply under;exact aa|apply under;exact tt|apply under;exact xx|].
 match goal with |-derives ?K _=>change (derives K (ArithmeticNormalHistorySyntax.history (rename_term (fun i=>2+i) (runs M)) (up 2 (p 4)) (up 2 n) (root (up 2 a) (up 2 t) (up 2 x)) (Var 1) (Succ (up 2 r)) (Var 0))) end.
 rewrite ArithmeticParallelPassBounds.runs_rename;unfold up;rewrite <-(ArithmeticWorkerBodyParallelRoot.root_rename a t x (fun i=>2+i));apply here.
Defined.
Definition certificate M n a t C x r:=exists_block 7 (space 7 M)
 (let p:=slots (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) in
 And (ready (up 7 M) p) (And (result (up 7 M) p (up 7 n) (up 7 a) (up 7 t) (up 7 x) (up 7 r))
 (result (up 7 M) p (up 7 n) (up 7 a) (up 7 C) (up 7 x) (up 7 r)))).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Theorem refine G P h M b T n a t C x r (MP:derives G (conditions P)) (NF:derives G (parts P n a t C x))
 (H:derives G (ArithmeticTypedSourceParallelEntries.certificate h M b T n a t C x (Succ r))):derives G (certificate M n a t C x r).
Proof.
 pose (V:=space 7 M);pose proof (push 7 V G _ MP) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 7 V G _ NF) as ff;unfold raise in ff;rewrite ArithmeticTypedSourceParallelEntries.parts_rename in ff.
 unfold ArithmeticTypedSourceParallelEntries.certificate in H;unfold certificate;lazymatch type of H with derives _ (exists_block 7 ?V ?A)=>refine (ArithmeticBoundedBlockMapping.map_block 7 V G A _ _ H) end.
 match goal with |-derives (?F::?K) _=>pose proof (here K F) as R end.
 apply and_intro;[get R|apply and_intro];(eapply (enrich _ (rename_parameters (fun i=>7+i) P) (up 7 h) (up 7 M) (up 7 b) (up 7 T));[apply under;exact mm|get R|apply under;get ff|apply under;get ff|apply under;get ff|get R]).
Qed.
Theorem application G b (e:fs) mid stop r d z C (p w:fs) mode
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data (at_model mid) p mode w))
 (H:derives G (ArithmeticTypedSourceGradeCertificate.grade (at_model mid) (p 0) (p 1) (ArithmeticTypedSourceBinderPackets.pi (p 6) (p 7)) d)):
 derives G (certificate (e 4) (p 0) (ArithmeticTypedSourceParallelEntries.annotation mode w) (ArithmeticTypedSourceParallelEntries.subject mode w) (w 11) (w 2) (w 15)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))) as M.
 eapply (refine _ (at_model mid) (e 3) (e 4) (e 5) (e 6));[exact M|exact (ArithmeticTypedSourceParallelEntries.selected _ _ _ _ mode M D)|exact (ArithmeticTypedSourceParallelEntries.application G b e mid stop r d z C p w mode E SG F O L D H)].
Qed.
Theorem beta G (e:fs) a b c r d u v w (p wa wc wt wx:fs) (T:ArithmeticSourceBinderTrip.trip G e a b d u v w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (B:derives G (ArithmeticSourceBinderDomain.basis false e a d p))
 (HA:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (ArithmeticSourceBetaChildren.params p) wa))
 (HC:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (ArithmeticSourceBetaChildren.params p) wa wc))
 (HT:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (ArithmeticSourceBetaChildren.params p) wa wt))
 (HX:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (ArithmeticSourceBetaChildren.params p) wx)):
 derives G (certificate (e 4) (p 2) (wa 7) (wt 7) (wc 7) (wx 7) (p 12)).
Proof.
 pose proof (ArithmeticSourceBinderTrip.body_paid T) as F.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))) as M.
 eapply (refine _ (at_model w) (e 3) (e 4) (e 5) (e 6));[exact M| |exact (ArithmeticTypedSourceParallelEntries.beta G e a b c r d u v w p wa wc wt wx T O B HA HC HT HX)].
 unfold parts;apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;first [exact HA|exact HT|exact HC|exact HX].
Qed.
End ArithmeticTypedSourceParallelResiduals.
Print Assumptions ArithmeticTypedSourceParallelResiduals.application.
Print Assumptions ArithmeticTypedSourceParallelResiduals.beta.
