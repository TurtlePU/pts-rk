(** The local proof key selects a digit on the original tower. Its lower
    bound pays for the source tags and its upper bound is the root receiver. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Request.
From ManuscriptWholeRoot Require Writer.
From ManuscriptFormationJoin Require SelectedRoot.
From ManuscriptSourceExit Require RootRows.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptPassSize Require SourcePhases PhaseDigit.
From ManuscriptUntaggedEquality Require SourceDigit.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBoundedDigits ArithmeticWorkerBodyEnvironment ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticBoundedDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition index (e:env)c:=SourcePhases.typing(SourcePhases.typing_base(e 15)(e 10)(e 8))(Succ c).
Lemma index_ren e c f:rn f(index e c)=index(act f e)(rn f c).
Proof.
 unfold index,SourcePhases.typing,SourcePhases.typing_base,SourcePhases.comparison,SourcePhases.compare_base,
 SourcePhases.twice,SourceSlots.source,SourceSlots.block,TraceWindow.source_levels.
 cbn[rename_term];rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity.
Qed.
Lemma fee G e (entry:derives G(TraceEntry.entry e)):le G(Workspace.price(Storage.ceiling(e 0)))(e 17).
Proof.
 pose(env:=and_left _ _ _(and_right _ _ _ entry)).
 pose(room:=and_right _ _ _(and_right _ _ _(Resources.fixed _ e env))).
 pose(paid:=transitive _ _ _ _ (SelectedRoot.fee G(e 0))
   (transitive _ _ _ _ (and_left _ _ _ room)(and_left _ _ _(and_right _ _ _(and_right _ _ _ room))))).
 eapply transitive;[|exact paid]. change(le G(Workspace.price(Storage.ceiling(e 0)))(Workspace.price(Workspace.price(e 0)))).
 apply ArithmeticTermTowerBounds.monotone.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0)) G (fun _=>e 0)(e 0)(fun _=>reflexive G _)) as k.
 rewrite TagPackets.ceiling_sub in k. eapply transitive;[exact k|].
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
Lemma below G e c t T (entry:derives G(TraceEntry.entry e))(tree:derives G(Writer.original e c t T))
 (position:derives G(Writer.position e c)):le G c(e 8).
Proof.
 pose(frame:=and_left _ _ _ entry).
 pose(root:=and_right _ _ _(and_left _ _ _(and_right _ _ _ frame))).
 exact(PhysicalOccurrence.below_root G(e 20)(e 8)c(Payment.within _ _ _ _ _ 0 root)(Payment.within _ _ _ _ _ 0 tree)position).
Qed.
Theorem open_at G e c z Z(entry:derives G(TraceEntry.entry e))(last:derives G(RootRows.mark e z))
 (occ:le G c(e 8))
 (use:forall J f,mv G J f->forall local,
  derives J(Request.stage(act f e)(rn f c)local)->le J(Workspace.price(Storage.ceiling(rn f(e 0))))local->
  le J local(rn f z)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(frame:=and_left _ _ _ entry). pose(env:=and_left _ _ _(and_right _ _ _ entry)).
 pose(segment:=Resources.tower _ _ env).
 pose(keys:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ occ).
 pose(fits:=PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame keys).
 eapply(ArithmeticSourceModelWitnesses.with_digit G(e 11)(e 12)(e 13)(e 14)(index e c)Z segment fits).
 intros J f u m _ dig.
 change(derives J(ArithmeticBoundedDigits.digitF(rn f(e 14))(rn f(e 13))(rn f(index e c))u))in dig.
 rewrite index_ren in dig.
 pose proof(m _ entry)as facts;rewrite TraceEntry.entry_ren in facts.
 pose(a:=act f e). pose(fm:=and_left _ _ _ facts). pose(tables:=and_left _ _ _(and_right _ _ _ facts)).
 pose(tower:=Resources.tower J a tables).
 pose(within:=PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ fm(m _ keys)).
 pose(root_end:=PhaseDigit.open_fits _ _ _ _ _ _ _ _ _ _ _ _ _ fm).
 pose proof(m _ last)as high;rewrite RootRows.mark_ren in high.
 apply(use J f m u dig).
 - eapply transitive;[exact(fee J a facts)|].
   eapply ArithmeticWorkerBodyEnvironment.digit_order;[exact tower| |exact within|
    exact(and_left _ _ _(and_right _ _ _(Resources.fixed _ a tables)))|exact dig].
   eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,zero|].
   eapply transitive;[apply PhaseDigit.above_source|apply ArithmeticAdditionCancellation.extend_right].
 - exact(ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ tower
    (PhaseDigit.ordered J _ _ _(m _ keys))root_end dig high).
Qed.
Print Assumptions open_at.
