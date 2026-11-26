(** At the selected firing, the initialized classifier copy carries a
    source table for its entire original applicative subtree. Each row
    recovers the original product and its two stamped children. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticSelectedStampStorage ArithmeticTypedSourceProductTyping ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable
 ArithmeticFusedSelectedSpineView ArithmeticFusedSelectedSpineChoice ArithmeticFusedSelectedSpineTotal ArithmeticFusedSelectedSpineInduction
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedApplication ArithmeticFusedSymbolicClassifierStamp ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSelectedClassifier ArithmeticFusedSelectedObserver
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation env:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation available:=ArithmeticFusedSelectedSpineChoice.available. Local Abbreviation input:=ArithmeticFusedSelectedSpineInduction.input.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation formed:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation slots:=ArithmeticFusedSymbolicClassifierRank.slots.
Local Abbreviation owners:=ArithmeticFusedSelectedClassifier.owners. Local Abbreviation ask:=ArithmeticFusedSelectedObserver.output.
Local Abbreviation sweep:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Definition present G f x:derives G(app_head(app f x)).
Proof.
 pose (p:=fun i:nat=>match i with 0=>x|_=>f end).
 eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ p).
 - intros [|[|j]] H;[apply ArithmeticCallBounds.forget_successor,second_bound|apply ArithmeticCallBounds.forget_successor,first_bound|lia].
 - cbn [subst_formula];rewrite assign_up;apply eq_reflexivity.
Defined.
Definition at_source G X S1 n D Z f x T result
 (M:derives G(ready X))(F:derives G(frame S1 X))(S:derives G(model X n D Z))(I:derives G(input X n D (app f x) T))
 (go:forall K g o,mv G K g->derives K(orig (ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)o)->
   derives K(row(ren g X)(rn g Z)(app(rn g f)(rn g x))(rn g T)(label o))->derives K(rename_formula g result)):derives G result.
Proof.
 assert (found:derives G(available X Z (app f x)T)).
 { eapply or_elim;[exact (ArithmeticFusedSelectedSpineTotal.total G X S1 n D Z (app f x)T M F S I)|apply false_elim;eapply imp_elim;[apply here|apply under,present]|apply here]. }
 eapply ArithmeticFusedSelectedSpineChoice.open_choice;[exact found|];intros J g l m r;rewrite binary_rename in r.
 pose proof (m _ S) as s;rewrite ArithmeticFusedSelectedSpineTable.model_ren in s.
 eapply (ArithmeticFusedSelectedSpineView.view J (ren g X)(rn g n)(rn g D)(rn g Z)(rn g f)(rn g x)(rn g T)l);[exact s|exact r|].
 intros K h o mh rr label0 _ _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (both:=ArithmeticSourceStageSelection.compose G J K g h m mh).
 rewrite ren_comp,!rename_term_comp in rr.
 eapply (go K (fun i=>h(g i)) o both);[exact rr|].
 pose proof (mh _ r) as have;rewrite row_ren,binary_rename,ren_comp,!rename_term_comp in have.
 eapply ArithmeticFactTransport.transport;[|exact have];repeat first [split|exact tt|apply eq_reflexivity|exact label0].
Qed.
Theorem at_firing G X S1 D A fn x c a i b j p s r old d P previous new extra result
 (M:derives G (ready X))(I:derives G (frame S1 X))(form:derives G (formed (obs X)(s 1) D A (app fn x)c a i b j))
 (F:sweep G p old s d r P)(domain:derives G(Eq i(s 7)))(run:adv G (s 1)(app fn x)(r 6)previous new)
 (go:forall J f table o,mv G J f->
  derives J(model (ren f X)(Succ(rn f(s 1)))(env(rn f D)(rn f A))table)->
  derives J(orig (ren f X)(Succ(rn f(s 1)))(env(rn f D)(rn f A))(rn f fn)(rn f x)(sort(rn f b))o)->
  derives J(row (ren f X)table(app(rn f fn)(rn f x))(sort(rn f b))(label o))->
  derives J(ArithmeticSelectedStampStorage.sel (obs(ren f X))(selections(ren f X))(Succ(rn f(s 1)))Zero(app(rn f fn)(rn f x))(label o)(rn f i))->
  forall W R C T,ask J (slots (ren f X)(rs f p)(rs f s)(rs f r)(rn f d)(app(rn f fn)(rn f x))(label o)Zero(rn f new)W R C T)
   (owners (ren f X)(rs f p))(rn f extra)(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact (ArithmeticFusedSelectedSpineTable.fresh G X (Succ(s 1))(env D A))|].
 match goal with |-derives (?E::?U) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G E);pose (J:=E::U) end.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii.
 pose proof (m _ form) as ff;rewrite ArithmeticTypedSourceProductTyping.components_rename,binary_rename in ff.
 pose (ctx:=env(shift_term D)(shift_term A));assert (tbl:derives J(model(ren S X)(Succ(shift_term(s 1)))ctx(Var 0))).
 { unfold ctx,shift_term;rewrite <-binary_rename;eapply and_right;apply here. }
 eapply (at_source J (ren S X) _ (Succ(shift_term(s 1)))ctx(Var 0)(shift_term fn)(shift_term x)(sort(shift_term b)));
 [exact mm|exact ii|exact tbl|apply and_intro;field ff|].
 intros K g o mg src source_row;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (z:=fun j=>g(S j));pose (both:=ArithmeticSourceStageSelection.compose G J K S g m mg).
 unfold ctx,shift_term in src,source_row;rewrite ren_comp in src,source_row.
 repeat rewrite binary_rename in src;repeat rewrite ArithmeticArgumentPruning.unary_rename in src;cbn [rename_term] in src;repeat rewrite rename_term_comp in src.
 repeat rewrite binary_rename in source_row;repeat rewrite ArithmeticArgumentPruning.unary_rename in source_row;repeat rewrite rename_term_comp in source_row.
 pose proof (both _ M) as mk;rewrite ArithmeticSelectedStampLeaves.ready_ren in mk.
 pose proof (both _ I) as ik;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ik.
 pose proof (both _ form) as fk;rewrite ArithmeticTypedSourceProductTyping.components_rename,binary_rename in fk.
 pose proof (mg _ tbl) as tk;rewrite ArithmeticFusedSelectedSpineTable.model_ren,ren_comp in tk;unfold ctx,shift_term in tk;rewrite binary_rename in tk;cbn [rename_term] in tk;rewrite !rename_term_comp in tk.
 pose (mark:=ArithmeticFusedSelectedApplication.mark_origin K (ren z X) _ (rn z(s 1))(rn z D)(rn z A)(rn z fn)(rn z x)(rn z c)(rn z a)(rn z i)(rn z b)(rn z j)o mk ik fk src).
 pose proof (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ both run) as developed;rewrite binary_rename in developed.
 eapply (ArithmeticFusedSelectedClassifier.at_firing K (ren z X)(rn z D)(rn z A)(app(rn z fn)(rn z x))(rn z i)(label o)Zero
  (rs z p)(rs z s)(rs z r) old (rn z d)_ (rn z previous)(rn z new)(rn z extra)).
 - exact mk.
 - exact (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ both F).
 - eapply and_right;exact mark.
 - exact (both _ domain).
 - exact developed.
 - exact (go K z (rn g(Var 0))o both tk src source_row (and_right _ _ _ (and_right _ _ _ mark))).
Qed.
End ArithmeticFusedSelectedSpineStart.
Print Assumptions ArithmeticFusedSelectedSpineStart.at_firing.
