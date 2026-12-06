(** Discharge the literal beta equality from the two typed, normal
    endpoints of the selected histories. Both original substitutions,
    all three source readbacks and both identity readbacks are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticSourceTypedEndpoint ArithmeticSourceBetaRawClock ArithmeticSourceSubstitutionDestination ArithmeticSourceSubstitutionReadbackInputs ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticSourceBetaChildren ArithmeticTypedSourceBetaDispatch ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedSourceImages ArithmeticSourceTreeInduction
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticModelCarrier ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourceGradeCertificate ArithmeticSourcePremiseInduction.
Module ArithmeticSourceBetaDirect.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation fs:=(nat->term).
Local Abbreviation fields:=ArithmeticSourceSubstitutionReadbackInputs.fields.
Local Abbreviation args:=ArithmeticSourceBetaChildren.params.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Opaque iterate.
Definition answer Z (p:fs):=And (ArithmeticSourceBetaChildren.answer Z p) (ArithmeticTypedSourceGradeCertificate.grade Z (p 2)(p 3)(p 18)(p 14)).
Lemma answer_ren Z p f:rename_formula f (answer Z p)=answer (rename_parameters f Z)(ArithmeticSourcePremiseInduction.acted f p).
Proof. unfold answer;cbn [rename_formula];rewrite ArithmeticSourceBetaChildren.answer_rename,ArithmeticTypedSourceGradeCertificate.grade_rename;reflexivity. Qed.
Theorem from_histories G (e:fs) P Z d (p wa wc wt wx:fs) v q j h u z
 (MP:derives G (conditions P)) (MZ:derives G (conditions Z)) (ME:ArithmeticSourceTreeInduction.certificate G e)
 (F:derives G (ready v q)) (W:derives G (Le (e 0) v)) (P0:derives G (Le (syntax_bound P) v)) (P1:derives G (Le (normal_bound P) v))
 (S:derives G (Le (iterate 1356 v) (syntax_bound Z))) (N:derives G (Le (iterate 1356 v) (normal_bound Z)))
 (NV:derives G (fact (e 1) (Succ(e 0)) Natural [p 13;p 14])) (R:derives G (ArithmeticSourceBetaChildren.raw e d p))
 (DA:derives G (ArithmeticTypedSourceBetaDispatch.domain P (args p) wa)) (DC:derives G (ArithmeticTypedSourceBetaDispatch.cod P (args p) wa wc))
 (DT:derives G (ArithmeticTypedSourceBetaDispatch.body P (args p) wa wt)) (DX:derives G (ArithmeticTypedSourceBetaDispatch.argument P (args p) wx))
 (H:derives G (next (share v q) (p 2)(wt 7)(wx 7) j (p 12) u)) (K:derives G (next (share v q) (p 2)(wc 7)(wx 7) h (p 12) z))
 (T:derives G (typed Z (p 2)(p 3) u z (p 13))):derives G (answer Z p).
Proof.
 pose (a:=fields e (p 2)(p 17)(wx 7)(p 9)(wt 7)(p 19)(wt 5)(wx 5)).
 pose (b:=fields e (p 2)(p 17)(wx 7)(p 7)(wc 7)(p 18)(wc 5)(wx 5)).
 pose proof (ArithmeticSourceSubstitutionReadbackInputs.beta_rows G e P d p wa wc wt wx MP ME R DC DT DX) as rows.
 pose proof (ArithmeticSourceSubstitutionReadbackInputs.left_read _ _ _ _ _ _ _ DA) as ad.
 pose proof (and_left _ _ _ (and_right _ _ _ T)) as nf;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ T))) as nz.
 pose proof (ArithmeticSourceBetaRawClock.original G P a Z (p 5)(wa 5)(wa 7) v q Z u (p 12) j (and_left _ _ _ rows) ad W F P0 P1 MZ S N MZ nf H) as reads.
 pose proof (height_monotone 1100 1356 ltac:(lia) G v) as slack.
 pose proof (ArithmeticSourceSubstitutionDestination.accept G P b v q Z Z z (p 12) h (and_right _ _ _ rows) W F P0 P1 MZ
 (transitive _ _ _ _ slack S) (transitive _ _ _ _ slack N) MZ nz K) as c.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ H) as eu.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ K) as ez.
 eapply (ArithmeticSourceTypedEndpoint.conclude _ _ v _ _ _ _ _ u z (p 13)(p 14));
 [exact MZ|exact S|exact N| |apply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact eu|apply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact ez| |exact reads|exact c|exact T].
 - eapply transitive;[exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 ad)|exact P1].
 - eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact W|eapply transitive;[apply increasing|exact S]]|exact ME|exact (original_model _ _ MZ)|exact NV].
Qed.
End ArithmeticSourceBetaDirect.
Print Assumptions ArithmeticSourceBetaDirect.from_histories.
