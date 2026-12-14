(** A one-round application history decides the actual final head. Its
    lambda branch supplies a scoped capture at digit zero; no normality
    of the final subject is needed for this case split. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceLocations
 ArithmeticTypedSourceTransfer ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticCapturedSourceScopes
 ArithmeticApplicationResidualCases ArithmeticApplicationHistoryCases ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticNeutralApplicationResiduals ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticResidualTriple ArithmeticTypedSourceParallelContractum
 ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaApplicationParts
 ArithmeticTypedSourceImages ArithmeticSelectedSourceHistories ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticSourceStageSelection ArithmeticScopedApplicationCases
 ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticTypedEnvironmentSyntax ArithmeticBoundedDigitSubstitution.
Module ArithmeticRankOneApplicationCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation inputs:=ArithmeticScopedApplicationCases.inputs.
Local Abbreviation exposed:=ArithmeticScopedApplicationCases.exposed.
Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation app:=(binary TApp).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.

Theorem single G p n t u l H (E:derives G (Eq l (Succ Zero)))
 (T:derives G (hist (p 0)(p 5) n t u l H)):derives G (actual p n t u).
Proof.
 pose proof (ArithmeticNormalHistoryTraversal.previous G (p 0)(p 5) n H l Zero t E
   (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ T)
   (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ T)) as step.
 eapply ex_elim;[exact step|].
 match goal with |-derives (?A::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A);pose proof (and_right _ _ _ (here J A)) as got end.
 pose proof (m _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ T)) as last;
   rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in last.
 unfold shift_formula;rewrite actual_rename.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;exact got].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply and_left;exact got|exact last]|exact tt]]].
Qed.

Lemma capture_ren p q s n r u F V k z f a g:
 rename_formula g (cap p q s n r u F V k z f a)=
 cap (ren g p)(ren g q)(ren g s)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g k)(rn g z)(rn g f)(rn g a).
Proof. unfold cap;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.beta_rename,!ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.

Theorem from_rows G e mid v W R p q s y I a J b K X
 (P:paid G e mid (s 5) v)(T:derives G (inputs mid v W R p q s))
 (Y:derives G (row p (s 0)(s 2)(s 1)(s 5)(s 6) y I))
 (A:derives G (row q (s 0)(s 3)(s 1)(s 5)(s 7) a J))
 (B:derives G (row q (s 0)(s 4)(s 1)(s 5)(s 8) b K))
 (One:derives G (Eq (s 5)(Succ Zero)))
 (plain:derives G (Imp (Not(lambda(s 7))) X))
 (hit:exposed G p q (s 0)(s 5)(s 6)(s 7)(s 8) X):derives G X.
Proof.
 pose proof (and_right _ _ _ Y) as yh;pose proof (and_right _ _ _ A) as ah;pose proof (and_right _ _ _ B) as bh.
 assert (one:derives G (Le (Succ Zero)(s 5))) by (eapply right_equality;[apply symmetry;exact One|apply reflexive]).
 pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ yh) as dy.
 pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ ah) as da.
 pose proof (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ bh) as db.
 assert (scy:sc G (s 0)(s 6)).
 { exists W,R;split;[get T|]. eapply (ArithmeticCapturedSourceScopes.in_table _ _ _ _ _ p _ _ _ _ _ _ _ _ _ _ P);[get T|get T|exact Y|get T|get T|apply zero|exact dy|get T|get T]. }
 assert (sca:sc G (s 0)(s 7)).
 { exists W,R;split;[get T|]. eapply (ArithmeticCapturedSourceScopes.in_table _ _ _ _ _ q _ _ _ _ _ _ _ _ _ _ P);[get T|get T|exact A|get T|get T|apply zero|exact da|get T|get T]. }
 assert (scb:sc G (s 0)(s 8)).
 { exists W,R;split;[get T|]. eapply (ArithmeticCapturedSourceScopes.in_table _ _ _ _ _ q _ _ _ _ _ _ _ _ _ _ P);[get T|get T|exact B|get T|get T|apply zero|exact db|get T|get T]. }
 pose proof (ArithmeticApplicationHistoryCases.computed G p q q (s 0) y a b (s 6)(s 7)(s 8)
   ltac:(get T) ltac:(get T) ltac:(get T)
   (ArithmeticApplicationResidualCases.raw G p q q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(get T) ltac:(get T) ltac:(get T) ltac:(get T) Y A B)
   (single _ _ _ _ _ _ _ One yh)(single _ _ _ _ _ _ _ One ah)(single _ _ _ _ _ _ _ One bh)) as effect.
 eapply or_elim;[exact effect|eapply imp_elim;[apply under;exact plain|eapply and_left;apply here]|].
 match goal with |-derives ?L _=>assert (m:ext G L (fun i=>i)) by (intros F h;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact h) end.
 specialize (hit _ _ (rn (fun i=>i) Zero)(rn (fun i=>i)(s 6))(rn (fun i=>i)(s 7))(rn (fun i=>i)(s 8)) m).
 rewrite <-capture_ren,!ArithmeticInductionSyntax.rename_identity in hit.
 rewrite !ArithmeticClauseRenaming.term_identity in hit.
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sca) as sa;
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scb) as sb;
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scy) as sy;
 rewrite !ArithmeticClauseRenaming.term_identity in sa,sb,sy.
 eapply hit;[exact sa|exact sb|exact sy|].
 apply and_intro;[apply under;exact one|apply and_intro;[apply here|apply and_intro;[|apply and_intro]]].
 - apply under;eapply (ArithmeticApplicationHistoryCases.suffix G p);[exact yh|exact one|exact dy].
 - apply under;eapply (ArithmeticApplicationHistoryCases.suffix G q);[exact ah|exact one|exact da].
 - apply under;eapply (ArithmeticApplicationHistoryCases.suffix G q);[exact bh|exact one|exact db].
Qed.
Theorem analyze G e mid v W R p q s h i j X
 (P:paid G e mid (s 5) v)(T:derives G (inputs mid v W R p q s))
 (Y:derives G (next0 p (s 0)(s 2)(s 1) h (s 5)(s 6)))
 (A:derives G (next0 q (s 0)(s 3)(s 1) i (s 5)(s 7)))
 (B:derives G (next0 q (s 0)(s 4)(s 1) j (s 5)(s 8)))
 (One:derives G (Eq (s 5)(Succ Zero)))
 (plain:derives G (Imp (Not(lambda(s 7))) X))
 (hit:exposed G p q (s 0)(s 5)(s 6)(s 7)(s 8) X):derives G X.
Proof.
 eapply (ArithmeticResidualTriple.three G (ArithmeticResidualTriple.Input p (s 0)(s 2)(s 1)(s 5)(s 6) h)
   (ArithmeticResidualTriple.Input q (s 0)(s 3)(s 1)(s 5)(s 7) i)(ArithmeticResidualTriple.Input q (s 0)(s 4)(s 1)(s 5)(s 8) j));[exact Y|exact A|exact B|].
 intros J g y I a A0 b B0 m y0 a0 b0.
 eapply (from_rows J _ (moved g mid)(rn g v)(rn g W)(rn g R)(ren g p)(ren g q)(ren g s) y I a A0 b B0);
 [exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m P)|carry m T ArithmeticScopedApplicationCases.inputs_ren|exact y0|exact a0|exact b0|exact (m _ One)| |exact (ArithmeticScopedApplicationCases.up _ _ _ _ _ _ _ _ _ _ _ m hit)].
 pose proof (m _ plain) as pl;unfold Not in pl;cbn [rename_formula] in pl;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in pl;exact pl.
Qed.

Theorem literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (One:derives G (Eq (p 12)(Succ Zero)))
 (plain:derives G (Imp (Not(lambda F)) X))
 (hit:exposed G (shr v q)(shr v q0)(p 2)(p 12) u F V X):derives G X.
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [MP MQ inc sx nx pay aux depth context].
 pose proof (ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as funded.
 destruct O as [[tr orig bg rw da db dt dx] gr D0 frm0 wh ch];pose (s:=fun ii=>nth ii [p 2;wx 7;wt 7;f;arg;p 12;u;F;V] Zero).
 assert (nt:derives G (nf (at_model w)(Succ(p 2))(wt 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt).
 pose proof (ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ MP nt E) as kids.
 eapply (analyze G e w v (syntax_bound(at_model b))(syntax_table(at_model b))(shr v q)(shr v q0) s j I K);
   [exact funded| |get wh|get HF|get HA|exact One|exact plain|exact hit].
 unfold inputs,ArithmeticScopedApplicationCases.inputs,s;cbn [nth];apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact MP|apply and_intro;[apply ArithmeticTypedSourceParallelContractum.shared_model;exact frm0|apply and_intro;[apply ArithmeticTypedSourceParallelContractum.shared_model;exact P0|apply and_intro;[exact (original_model _ _ MQ)|apply and_intro;[eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 201 1100);lia|exact pay]|apply and_intro;[eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dx|apply and_intro;[exact nt|apply and_intro;[get kids|apply and_intro;[get kids|exact E]]]]]]]]].
Qed.
End ArithmeticRankOneApplicationCases.
Print Assumptions ArithmeticRankOneApplicationCases.single.
Print Assumptions ArithmeticRankOneApplicationCases.from_rows.
Print Assumptions ArithmeticRankOneApplicationCases.literal.
