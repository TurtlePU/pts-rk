(** The selected-variable source of a newly exposed function. A real
    stamped substitution of the inserted lambda at its named variable
    determines the binder and both component grades for the next pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticLambdaCallOrigin
 ArithmeticLambdaGradeDecoration ArithmeticUniformSweepBetaSource ArithmeticUniformLambdaView ArithmeticUniformStampObservers
 ArithmeticRankedGradeFunctionality ArithmeticUniformRankedNodes ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticFreshProductGrades ArithmeticRankedLookupInterfaces
 ArithmeticTypedOffsetPrefix ArithmeticWorkerBodyLabelledLambda ArithmeticPairDeductions ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticVariableIndexObservation ArithmeticParallelHistorySortAgreement ArithmeticStampCopyProgram ArithmeticOffsetShiftProgram
 ArithmeticTreeDeductions ArithmeticOffsetSubstitutionSetup ArithmeticSelectedProductRoot ArithmeticUniformContractumSupply.
Module ArithmeticFusedSymbolicSelectedAlignment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation number:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation off:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts. Local Abbreviation op:=ArithmeticOccurrenceCopyDescent.move.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition hit_at G box k name old A t mark B u image
 (models:derives G (ArithmeticOccurrenceCopyDescent.models box))
 (copied:derives G (op box k (lam A t) mark (var name) old (lam B u) image)):
 derives G (And (ArithmeticOccurrenceVariableAction.num box name k)(And (Eq (lam B u)(lam A t))(Eq image mark))).
Proof.
 eapply (ArithmeticOccurrenceVariableAction.copy G box k (lam A t) mark name old (lam B u) image);[exact models|exact copied|].
 intros J f move;split.
 - intros y eq _;apply false_elim;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
   eapply (ArithmeticTreeDeductions.unary_distinct J TLam TVar);[discriminate|exact eq].
 - intros num e l;cbn [rename_formula];unfold ArithmeticOccurrenceVariableAction.num;rewrite ArithmeticCheckerFacts.fact_rename;apply and_intro;[exact num|apply and_intro;assumption].
Defined.
Definition hit G box k name old A t mark B u image
 (models:derives G (ArithmeticOccurrenceCopyDescent.models box))
 (copied:derives G (op box k (lam A t) mark (var name) old (lam B u) image)):=
 and_right _ _ _ (hit_at G box k name old A t mark B u image models copied).
Definition source_number G Y n D name T box k
 (model:derives G (ArithmeticHereditaryNormalSetup.conditions Y))
 (typedvar:derives G (typed Y n D (var name) T))
 (models:derives G (ArithmeticOccurrenceCopyDescent.models box))
 (num:derives G (ArithmeticOccurrenceVariableAction.num box name k)):
 derives G (number Y name k).
Proof.
 eapply (ArithmeticVariableIndexObservation.observe G Y n D name T);[exact model|exact typedvar|].
 intros K f i mv actual;rewrite ArithmeticWorkerBodyLabelledLambda.number_rename.
 pose proof (mv _ num) as seen;unfold ArithmeticOccurrenceVariableAction.num in seen;rewrite ArithmeticCheckerFacts.fact_rename in seen.
 pose proof (mv _ (and_left _ _ _ models)) as boxes;rewrite ArithmeticCheckerFacts.model_rename in boxes.
 pose proof (mv _ (ArithmeticHereditaryNormalSetup.original_model G Y model)) as current;rewrite ArithmeticCheckerFacts.model_rename in current.
 assert (same:derives K (Eq i (rn f k))) by (eapply ArithmeticParallelHistorySortAgreement.number;[exact current|exact boxes|apply eq_reflexivity|exact actual|exact seen]).
 eapply ArithmeticFactTransport.transport;[|exact actual];fields.
Defined.
Definition direct G X p n D A t cv i j l h z flag d m B u label g al bl ag bg dom ah bh
 (mx:derives G (ready X))(mp:derives G (ArithmeticUniformStampObservers.models p))
 (source:derives G (ArithmeticLambdaGradeDecoration.marked X n D A t cv i j l h z flag))
 (operator:derives G (view p d m B u label g al bl ag bg dom ah bh))
 (terms:derives G (Eq (lam B u)(lam A t)))(labels:derives G (Eq label (bind cv i l z))):
 derives G (And (Eq i dom)(Eq j bg)).
Proof.
 pose (st:=transitivity _ _ _ _ (symmetry _ _ _ labels) (and_left _ _ _ operator)).
 pose (dl:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ st)).
 pose (lb:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ st)).
 pose (eq:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ terms).
 assert (old:derives G (ArithmeticRankedRedexCases.entry (ArithmeticSelectedLambdaComparison.source X) Zero (Succ n) t z j flag))
 by (eapply and_left;eapply and_right;eapply and_left;do 2 eapply and_right;exact source).
 pose (actual:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ operator))).
 assert (entry:derives G (ArithmeticRankedRedexCases.entry (ArithmeticUniformRankedNodes.pars p) d (Succ m) t z bg bh)).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;exact actual].
   assert (l0:derives G (Eq bl z)) by (apply symmetry;exact lb);fields. }
 apply and_intro;[exact dl|].
 eapply (ArithmeticRankedGradeFunctionality.unique G (ArithmeticSelectedLambdaComparison.source X)(ArithmeticUniformRankedNodes.pars p) Zero (Succ n) d (Succ m) t z j flag bg bh);[unfold ArithmeticSelectedLambdaComparison.source,ArithmeticRankedRedexCases.model_at;get mx|get mp|exact old|exact entry].
Defined.
Section Selected.
Context (G:list formula)(X:settings)(a p s r:nat->term)(body U V l h z flag cut E name A C i j d:term)(P:ArithmeticOffsetSubstitutionSetup.parameters)(old:bool)
 (mx:derives G (ready X))(o:derives G (origin X a body U V l h z flag))
 (prefix:derives G (off (prefixes X)(Succ(a 0))(ctx a) cut E))
 (ty:derives G (typed (obs X)(Add (Succ(a 0)) cut)E(var name)(pi A C)))
 (num:derives G (number (obs X) name cut))
 (use_grades:derives G (grades (obs X)(Add (Succ(a 0)) cut) E A C i (s 7) j (s 10)))
 (site:frame G p old s d r P).
Let call_grades:=ArithmeticLambdaCallOrigin.at_call G X a body U V l h z flag cut E name A C i (s 7) j (s 10) mx o prefix ty num use_grades.
Let mv0:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ site.
Let result:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ site.
Definition selected box prior
 (models:derives G (ArithmeticOccurrenceCopyDescent.models box))
 (copy:derives G (op box cut (lam (a 2) body) (bind (a 5)(a 7) l z) (var name) prior (lam (r 2)(r 3)) (r 4))):
 derives G (align s r).
Proof.
 pose (picked:=hit _ _ _ _ _ _ _ _ _ _ _ models copy).
 pose (actual:=direct G X p (a 0)(a 1)(a 2) body (a 5)(a 7)(a 9) l h z flag d (s 1)(r 2)(r 3)(r 4)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
 mx mv0 (and_right _ _ _ o) result (and_left _ _ _ picked)(and_right _ _ _ picked)).
 apply and_intro;[exact (transitivity _ _ _ _ (and_left _ _ _ call_grades)(and_left _ _ _ actual))|
 exact (transitivity _ _ _ _ (and_right _ _ _ call_grades)(and_right _ _ _ actual))].
Defined.
Definition shifted O Y S0 k delta box oldmark
 (offset_model:derives G (ArithmeticOffsetShiftProgram.model O Y (Succ O) S0 (Succ O)))
 (offset:derives G (ArithmeticOffsetShiftProgram.fact S0 (Succ O) k delta (lam (a 2) body)(lam (r 2)(r 3))))
 (scope:derives G (ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [s 1;lam (r 2)(r 3)]))
 (models:derives G (ArithmeticOccurrenceCopyDescent.models box))
 (label:derives G (ArithmeticOccurrenceCopyDescent.sublabel box cut (bind (a 5)(a 7) l z)(var name) oldmark (r 4))):
 derives G (align s r).
Proof.
 pose (actual:=ArithmeticSelectedLambdaComparison.selected G X p (a 0)(a 1)(a 2) body (a 5)(a 7)(a 9) l h z flag d (s 1)(r 2)(r 3)(r 4)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
 O Y S0 k delta (box 2)(box 3)(box 0)(box 1) cut name oldmark mx mv0 (and_right _ _ _ o) result offset_model offset scope (and_left _ _ _ models)(and_right _ _ _ models) label num).
 apply and_intro;[exact (transitivity _ _ _ _ (and_left _ _ _ call_grades)(and_left _ _ _ actual))|
 exact (transitivity _ _ _ _ (and_right _ _ _ call_grades)(and_right _ _ _ actual))].
Defined.
Definition contract box prior goal (models:derives G (ArithmeticOccurrenceCopyDescent.models box))
 (copy:derives G (op box cut (lam (a 2) body) (bind (a 5)(a 7) l z) (var name) prior (lam (r 2)(r 3)) (r 4)))
 (use:ArithmeticUniformContractumSupply.result G p (ArithmeticUniformSweepBetaSource.worker p s r d)
 (ArithmeticUniformSweepBetaSource.own p) goal):derives G goal.
Proof. eapply ArithmeticUniformSweepBetaSource.contractum;[exact site|exact (selected _ _ models copy)|exact use]. Defined.
End Selected.
End ArithmeticFusedSymbolicSelectedAlignment.
Print Assumptions ArithmeticFusedSymbolicSelectedAlignment.contract.
