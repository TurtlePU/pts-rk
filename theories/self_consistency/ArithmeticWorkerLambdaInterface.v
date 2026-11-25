(** Compare two observations of a lambda at the literal run of the worker.
    Its actual source judgment pays for every auxiliary rank table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexCases ArithmeticRankedSubstitutionSyntax
 ArithmeticRankedSubstitutionSupply ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticPhysicalCopyWorker ArithmeticLambdaCopyInterface
 ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticWorkerLambdaInterface.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation mods:=ArithmeticUniformStampObservers.models.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation actual:=ArithmeticPhysicalCopyWorker.actual.
Local Abbreviation work:=ArithmeticPhysicalCopyWorker.work.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation copy:=ArithmeticGuardedContractumAmbient.copy.
Local Abbreviation ask:=ArithmeticRankedSubstitutionSyntax.input.
Definition shapes G p d n t l k j m x u t0 u0 (I:derives G (ask p d n t l k j m x u))(E:derives G (Eq t t0))(D:derives G (Eq u u0)):derives G (ask p d n t0 l k j m x u0).
Proof.
 apply and_intro;[eapply and_left;exact I|apply and_intro;[eapply and_left;eapply and_right;exact I|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact I];repeat first [split|exact tt|apply eq_reflexivity|exact E].
 - apply and_intro;[eapply and_left;do 3 eapply and_right;exact I|apply and_intro].
   + eapply ArithmeticFactTransport.transport;[|eapply and_left;do 4 eapply and_right;exact I];repeat first [split|exact tt|apply eq_reflexivity|exact E|exact D].
   + eapply ArithmeticFactTransport.transport;[|do 5 eapply and_right;exact I];repeat first [split|exact tt|apply eq_reflexivity|exact D].
Qed.
Definition concrete G s P Z C p A t B u l g1 a0 b0 x0 y0 i0 h0 j0 a1 b1 x1 y1 i1 h1 j1
 (F:actual G s P Z C)(M:derives G (mods p))(CM:derives G (graph s C))(R:derives G (ArithmeticCheckerFacts.model (s 13)(s 14)(Succ(s 13))))
 (H:derives G (copy s C l))(E:derives G (Eq (s 30)(lam A t)))(D:derives G (Eq (s 36)(lam B u)))
 (old:derives G (view p (s 28)(s 29) A t (s 31)(s 32) a0 b0 x0 y0 i0 h0 j0))
 (new:derives G (view p (s 9)(s 35) B u l g1 a1 b1 x1 y1 i1 h1 j1)):derives G (And (Eq i0 i1)(Eq y0 y1)).
Proof.
 destruct F as [rs tb sm sr si];pose (q:=work s P Z C).
 eapply (ArithmeticLambdaCopyInterface.compare G q p p (s 28)(s 29) A t (s 31)(s 32)(s 33)(s 34) Zero (s 35)(s 17) B u
 (ArithmeticStampCopySupply.copy_cap s) C (s 13)(s 14) l (s 28)(s 29)(s 32) a0 b0 x0 y0 i0 h0 j0 (s 9) g1 a1 b1 x1 y1 i1 h1 j1);
 [exact sm|exact tb|exact rs| |exact (shapes _ q _ _ _ _ _ _ _ _ _ _ _ si E D)|exact M|exact M|exact old|exact new|exact CM|exact R|].
 - eapply ArithmeticFactTransport.transport;[|exact sr];repeat first [split|exact tt|apply eq_reflexivity|exact E].
 - eapply ArithmeticFactTransport.transport;[|exact H];repeat first [split|exact tt|apply eq_reflexivity|exact E].
Qed.
Theorem compare G s P C p A t B u l g1 a0 b0 x0 y0 i0 h0 j0 a1 b1 x1 y1 i1 h1 j1
 (F:fam G s P)(M:derives G (mods p))(CM:derives G (graph s C))(H:derives G (copy s C l))(E:derives G (Eq (s 30)(lam A t)))(D:derives G (Eq (s 36)(lam B u)))
 (old:derives G (view p (s 28)(s 29) A t (s 31)(s 32) a0 b0 x0 y0 i0 h0 j0))
 (new:derives G (view p (s 9)(s 35) B u l g1 a1 b1 x1 y1 i1 h1 j1)):derives G (And (Eq i0 i1)(Eq y0 y1)).
Proof.
 eapply (ArithmeticPhysicalCopyWorker.supply G s P C);[exact F|exact CM|];intros J f Z mv state.
 eapply (concrete J (ren f s)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P) Z (rn f C)(ren f p)(rn f A)(rn f t)(rn f B)(rn f u)(rn f l)(rn f g1));
 [exact state|pose proof (mv _ M) as v;rewrite ArithmeticUniformStampObservers.models_ren in v;exact v|
 pose proof (mv _ CM) as v;rewrite ArithmeticStampCopySupply.graph_rename in v;exact v|
 pose proof (mv _ (ArithmeticRankedSubstitutionSupply.raw_model _ _ _ F)) as v;rewrite ArithmeticCheckerFacts.model_rename in v;exact v|
 pose proof (mv _ H) as v;rewrite ArithmeticGuardedContractumAmbient.copy_ren in v;exact v|
 pose proof (mv _ E) as v;cbn [rename_formula] in v;rewrite binary_rename in v;exact v|
 pose proof (mv _ D) as v;cbn [rename_formula] in v;rewrite binary_rename in v;exact v|
 pose proof (mv _ old) as v;rewrite ArithmeticUniformLambdaView.parts_ren in v;exact v|
 pose proof (mv _ new) as v;rewrite ArithmeticUniformLambdaView.parts_ren in v;exact v].
Qed.
End ArithmeticWorkerLambdaInterface.
Print Assumptions ArithmeticWorkerLambdaInterface.compare.
