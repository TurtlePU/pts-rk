(** Original applications and application equalities use the same two real
    child outputs. A lambda uses its whole selected subject history. A
    neutral application uses its own normal form and an empty suffix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticModelCarrier ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticSourceTreeInduction ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceImages ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypedSourceBinderPackets
 ArithmeticSourceSubstitutionReadbackInputs ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceSubstitutionDestination ArithmeticSelectedSourceHistories
 ArithmeticSourceApplicationDestination ArithmeticSourceTypedEndpoint ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceCanonicalUse
 ArithmeticTypedSourceBoundedSupport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticLambdaWorkerProfile ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticWorkerTransportNeutral.
Module ArithmeticSourceApplicationDirect.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=ArithmeticTypedSourceBinderPackets.pi.
Local Abbreviation data:=ArithmeticTypedSourceApplicationCases.data.
Local Abbreviation node:=ArithmeticTypedSourceApplicationCases.node.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation annotation:=ArithmeticTypedSourceParallelEntries.annotation.
Local Abbreviation subject:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Opaque iterate.
Definition output mode (w:fs) u:=match mode with None=>u|Some k=>app (node (Some k)(w 0)(w 1))(w 2) end.
Definition length (mode:option ArithmeticWorkerTransportNeutral.kind) r:=match mode with None=>Succ r|Some _=>Zero end.
Definition result Z (p:fs) s d:=And (ArithmeticTypedSourceApplicationDispatch.out Z p s) (grade Z (p 0)(p 1) s d).
Lemma result_ren Z p s d h:rename_formula h (result Z p s d)=result (rename_parameters h Z)(ArithmeticTypedSourceApplicationCases.act h p)(rename_term h s)(rename_term h d).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticTypedSourceApplicationDispatch.out_rename,ArithmeticTypedSourceGradeCertificate.grade_rename;reflexivity. Qed.
Definition chosen G P (p w:fs) mode v q u L (N0:derives G (Le (normal_bound P) v)) (D:derives G (data P p mode w))
 (H:derives G (seen v q (p 0)(annotation mode w)(subject mode w)(w 2)(w 15) u L)):
 derives G (prefix (runs v)(q 4)(p 0)(app (node mode (w 0)(w 1))(w 2))(output mode w u)(length mode (w 15))).
Proof.
 destruct mode as [k|].
 - eapply ArithmeticSourceApplicationDestination.still.
   + eapply transitive;[exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ P _ _ _ _ 3 (and_left _ _ _ (and_right _ _ _ D)))|exact N0].
   + eapply transitive;[exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ P _ _ _ _ 3 (and_right _ _ _ (and_right _ _ _ D)))|exact N0].
 - eapply ArithmeticLambdaWorkerProfile.prefix_value;eapply and_left;exact H.
Defined.
Theorem from_histories G (e:fs) P Z (p w:fs) mode s d v q L K u z
 (MP:derives G (conditions P)) (MZ:derives G (conditions Z)) (ME:ArithmeticSourceTreeInduction.certificate G e)
 (W:derives G (Le (e 0) v)) (P0:derives G (Le (syntax_bound P) v)) (P1:derives G (Le (normal_bound P) v))
 (BS:derives G (Le (iterate 1356 v) (syntax_bound Z))) (BN:derives G (Le (iterate 1356 v) (normal_bound Z)))
 (S:derives G (fact (e 1)(Succ(e 0)) Substitute [Zero;p 4;p 7;s])) (D:derives G (data P p mode w))
 (GD:derives G (grade P (p 0)(p 1)(pi (p 6)(p 7)) d)) (F:derives G (ready v q))
 (H:derives G (seen v q (p 0)(annotation mode w)(subject mode w)(w 2)(w 15) u L))
 (C:derives G (seen v q (p 0)(annotation mode w)(w 11)(w 2)(w 15) z K))
 (T:derives G (typed Z (p 0)(p 1)(output mode w u) z (w 16))):derives G (result Z p s d).
Proof.
 pose proof (ArithmeticSourceSubstitutionReadbackInputs.application_row G e P p w mode s MP ME S D) as sub.
 pose proof (chosen G P p w mode v q u L P1 D H) as path.
 pose proof (and_left _ _ _ (and_right _ _ _ T)) as nu;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ T))) as nz.
 pose proof (and_left _ _ _ D) as children;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ children))) as fun0.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ children)))) as arg.
 pose proof (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ fun0) as df.
 pose proof (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ arg) as dx.
 pose proof (and_left _ _ _ (and_right _ _ _ D)) as dr;pose proof (and_right _ _ _ (and_right _ _ _ D)) as dy.
 pose proof (height_monotone 1100 1356 ltac:(lia) G v) as slack.
 pose proof (transitive _ _ _ _ slack BS) as bs;pose proof (transitive _ _ _ _ slack BN) as bn.
 pose proof (ArithmeticSourceApplicationDestination.accept _ P Z Z v q _ _ _ _ _ _ _ _ _ MP MZ MZ F P0 P1 bs bn df dx nu path) as left.
 pose proof (ArithmeticSourceApplicationDestination.accept _ P Z Z v q _ _ _ _ _ _ _ _ _ MP MZ MZ F P0 P1 bs bn dr dy nu path) as right.
 pose proof (ArithmeticSourceSubstitutionDestination.accept _ P _ v q Z Z _ _ _ sub W F P0 P1 MZ bs bn MZ nz (and_right _ _ _ C)) as cod.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_prefix _ _ _ _ _ _ _ path) as eu.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ (and_right _ _ _ C)) as ez.
 assert (natv:derives G (ArithmeticTypedSourcePackets.nat_value Z (w 16)(w 17))).
 { eapply (ArithmeticModelCarrier.original_fact G (syntax_bound P) (syntax_bound Z) (syntax_table P));[eapply transitive;[exact P0|eapply transitive;[apply increasing|exact BS]]|exact (original_model _ _ MP)|exact (original_model _ _ MZ)|].
   do 4 apply and_right in children;eapply and_left;eapply and_right;exact children. }
 pose proof (ArithmeticSourceTypedEndpoint.conclude G Z v (p 0)(p 1)(app (p 2)(p 4))(app (p 3)(p 5)) s (output mode w u) z (w 16)(w 17)
 MZ BS BN (transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ P _ _ _ _ 0 df) P1)
 (ArithmeticGreedyLocalPrice.endpoint _ _ _ (and_left _ _ _ eu)) (ArithmeticGreedyLocalPrice.endpoint _ _ _ (and_left _ _ _ ez))
 natv (and_intro _ _ _ left right) cod T) as sol.
 apply and_intro;[eapply and_left;exact sol|eapply ArithmeticTypedSourceGradeCertificate.transfer;[apply ArithmeticTypedSourceCanonicalUse.same;exact MZ| |eapply and_right;exact sol]].
 eapply and_right;eapply ArithmeticTypedSourceGradeCertificate.product;[exact MP|apply ArithmeticTypedSourceBoundedSupport.same_context;exact MP|exact D|exact GD].
Qed.
End ArithmeticSourceApplicationDirect.
Print Assumptions ArithmeticSourceApplicationDirect.from_histories.
