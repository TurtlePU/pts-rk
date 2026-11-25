(** The raw substitution at the start of an actual source history need not
    be the one chosen in the small scope model. Original checker functionality
    identifies the two, giving scope at every captured contraction digit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepWindow
 ArithmeticCapturedDigitScope ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelEntries
 ArithmeticNeutralApplicationResiduals ArithmeticNormalHistorySyntax ArithmeticNeutralLiteralProduct ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticSourceLocations ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSubstitutionModelRecovery ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Module ArithmeticCapturedSourceScopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation it:=iterate.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation out:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation dig:=ArithmeticBoundedDigits.digitF.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Opaque iterate.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition at_input G mid p n x t y r u H y' (M:derives G (frame p))(R:derives G (row p n t x r u y H))
 (N:derives G (Le n (src mid)))(T:val G (it 21 (src mid)) n Zero x t y'):
 (sc G n y * derives G (Le (Add n y)(start mid)))%type.
Proof.
 destruct T as [S0 m0 s sy by0];pose proof (ArithmeticSubstitutionModelRecovery.cross_unique G _ S0 _ _ Zero x t y' y m0 (and_left _ _ _ M) s (and_left _ _ _ R)) as eq.
 split;[exact (ArithmeticCapturedDigitScope.scoped_equal _ _ _ _ sy eq)|].
 apply (ArithmeticProjectedSweepWindow.raw_size G mid n y);[exact N|eapply left_equality;[exact eq|exact by0]].
Defined.
Definition from_scoped G e mid r v p n x t y u H k z X (W:paid G e mid r v)(M:derives G (frame p))(R:derives G (row p n t x r u y H))
 (N:derives G (Le n (src mid)))(T:derives G (Le t (src mid)))(U:derives G (Le x (src mid)))(S:sc G n x)(F:sc G (Succ n) t)
 (K:derives G (Le k r))(D:derives G (dig H (Succ(p 0)) k z))
 (go:forall J f,ext G J f->sc J (rn f n)(rn f z)->derives J (Le (Add (rn f n)(rn f z))(out(rn f v)))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProjectedRawInput.observe G (it 21 (src mid)) n Zero x t);[exact S|exact F|apply zero|eapply transitive;[exact N|apply increasing]|eapply transitive;[exact U|apply increasing]|eapply transitive;[exact T|apply increasing]|].
 intros J f y' m yval;rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in yval.
 pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose proof (m _ R) as rr;rewrite ArithmeticNeutralApplicationResiduals.row_ren in rr.
 pose proof (m _ N) as nn;cbn [rename_formula] in nn;rewrite ArithmeticProjectedNormalSweeps.source_ren in nn.
 destruct (at_input J (moved f mid)(ren f p)(rn f n)(rn f x)(rn f t)(rn f y)(rn f r)(rn f u)(rn f H) y' mm rr nn yval) as [scope cheap].
 eapply (ArithmeticCapturedDigitScope.at_digit J _ (moved f mid)(rn f r)(rn f v)(ren f p)(rn f n)(rn f y)(rn f u)(rn f H)(rn f k)(rn f z));[exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m W)|exact mm|exact scope|exact cheap|eapply and_right;exact rr|exact (m _ K)|carry m D ArithmeticBoundedDigitSubstitution.bounded_digit_rename|].
 intros Z g mv sc0 bz;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in sc0;repeat rewrite ArithmeticEquality.rename_term_comp in bz;exact (go _ _ (join _ _ _ _ _ m mv) sc0 bz).
Qed.
Theorem actual G e mid r v p n x t y u H k z X (W:paid G e mid r v)(P:derives G (mods (at_model mid)))(M:derives G (frame p))(R:derives G (row p n t x r u y H))
 (U:derives G (nrm (at_model mid) n x))(T:derives G (nrm (at_model mid)(Succ n) t))(K:derives G (Le k r))(D:derives G (dig H (Succ(p 0)) k z))
 (go:forall J f,ext G J f->sc J (rn f n)(rn f z)->derives J (Le (Add (rn f n)(rn f z))(out(rn f v)))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ W) as bound.
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 0 U) bound) as nn.
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 1 U) bound) as xx.
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 1 T) bound) as tt.
 eapply (ArithmeticProjectedNormalInputs.with_inputs G (at_model mid)(at_model mid) n x t);[exact P|exact P|exact T|exact U|].
 intros J f m sx st;eapply (from_scoped J _ (moved f mid)(rn f r)(rn f v)(ren f p)(rn f n)(rn f x)(rn f t)(rn f y)(rn f u)(rn f H)(rn f k)(rn f z));[exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m W)|carry m M ArithmeticParallelPassObservation.frame_rename|carry m R ArithmeticNeutralApplicationResiduals.row_ren| | | |exact sx|exact st|exact (m _ K)|carry m D ArithmeticBoundedDigitSubstitution.bounded_digit_rename|].
 - pose proof (m _ nn) as a;cbn [rename_formula] in a;rewrite ArithmeticProjectedNormalSweeps.source_ren in a;exact a.
 - pose proof (m _ tt) as a;cbn [rename_formula] in a;rewrite ArithmeticProjectedNormalSweeps.source_ren in a;exact a.
 - pose proof (m _ xx) as a;cbn [rename_formula] in a;rewrite ArithmeticProjectedNormalSweeps.source_ren in a;exact a.
 - intros Z g mv sc0 bz;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in sc0;repeat rewrite ArithmeticEquality.rename_term_comp in bz;exact (go _ _ (join _ _ _ _ _ m mv) sc0 bz).
Qed.
Theorem in_table G e mid r v p n x t y u H k z U R (W:paid G e mid r v)(P:derives G (mods (at_model mid)))(M:derives G (frame p))(F:derives G (row p n t x r u y H))
 (A:derives G (nrm (at_model mid) n x))(T:derives G (nrm (at_model mid)(Succ n) t))(K:derives G (Le k r))(D:derives G (dig H (Succ(p 0)) k z))
 (O:derives G (model U R (Succ U)))(B:derives G (Le (it 201 v) U)):derives G (fact R (Succ U) Scope [n;z]).
Proof.
 eapply (actual G e mid r v p n x t y u H k z);[exact W|exact P|exact M|exact F|exact A|exact T|exact K|exact D|].
 intros J g m sc0 bz;rewrite fact_rename.
 pose proof (m _ B) as br;cbn [rename_formula] in br;rewrite iterate_rename,(iterate_add 153 48) in br.
 eapply (ArithmeticProjectedRawInput.small J (rn g U)(rn g R)(rn g n)(rn g z)(it 48 (rn g v)));[carry m O model_rename|exact sc0|apply successor_right;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact bz]|apply successor_right;eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact bz]|eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|exact br]].
Qed.
End ArithmeticCapturedSourceScopes.
Print Assumptions ArithmeticCapturedSourceScopes.actual.
Print Assumptions ArithmeticCapturedSourceScopes.in_table.
