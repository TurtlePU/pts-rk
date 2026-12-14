(** Carry a source lambda's domain and codomain grades through operational
    readbacks. The input of a sweep includes its actual body rank entry. A
    copy uses the ranked substitution worker's certified child result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedGradeFunctionality ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticLambdaGradeDecoration ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStructural ArithmeticRankedSubstitutionSupply ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticWorkerLambdaInterface ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRetainedBodyInterface.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation part:=ArithmeticUniformLambdaView.parts.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation stepframe:=ArithmeticUniformSweepStructural.frame.
Local Abbreviation view X n D A t g i j l h r v:=(ArithmeticLambdaGradeDecoration.marked X n D A t g i j l h r v).
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let q:=constr:(and_right _ _ _ A) in get q].
Definition marked (p:fs) d n A t l g i j (c:fs):=And (part p d n A t l g (c 0)(c 1)(c 2)(c 3)(c 4)(c 5)(c 6))(And (Eq i (c 4))(Eq j (c 3))).
Definition coords (a b x y c h j:term)(i:nat):=match i with 0=>a|1=>b|2=>x|3=>y|4=>c|5=>h|_=>j end.
Lemma marked_ren p d n A t l g i j c f:rename_formula f (marked p d n A t l g i j c)=marked (rs f p)(rn f d)(rn f n)(rn f A)(rn f t)(rn f l)(rn f g)(rn f i)(rn f j)(rs f c).
Proof. unfold marked;cbn [rename_formula];rewrite ArithmeticUniformLambdaView.parts_ren;reflexivity. Qed.
Definition recover G q p D N d n A t g i l r j h a b x y c z v g'
 (O:derives G (model q))(M:derives G (models p))(T:derives G (entry q D N t r j h))(V:derives G (part p d n A t (bind g i l r) g' a b x y c z v)):derives G (And (Eq i c)(Eq j y)).
Proof.
 pose proof (and_left _ _ _ V) as E;pose proof (ArithmeticPairDeductions.first _ _ _ _ _ E) as hdr;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ E) as kids.
 apply and_intro;[eapply ArithmeticPairDeductions.second;exact hdr|].
 assert (R:derives G (entry (pars p) d (Succ n) t r y v)).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_left;do 2 eapply and_right;exact V];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;eapply ArithmeticPairDeductions.second;exact kids]. }
 eapply (ArithmeticRankedGradeFunctionality.unique G q (pars p) D N d (Succ n) t r j h y v);[exact O|eapply and_left;eapply and_right;exact M|exact T|exact R].
Defined.
Definition origin G X p d n D A t g i j l h r v g' a b x y c z v' (M:derives G (ArithmeticSelectedStampLeaves.ready X))(U:derives G (models p))(V:derives G (view X n D A t g i j l h r v))(P:derives G (part p d n A t (bind g i l r) g' a b x y c z v')):derives G (marked p d n A t (bind g i l r) g' i j (coords a b x y c z v')).
Proof.
 apply and_intro;[exact P|]. eapply (recover G (ArithmeticSelectedLambdaComparison.source X) p Zero (Succ n) d n A t g i l r j v);[unfold ArithmeticSelectedLambdaComparison.source,model;get M|exact U|pose proof (and_right _ _ _ (and_right _ _ _ V)) as bd;eapply and_left;eapply and_right;eapply and_left;exact bd|exact P].
Defined.
Definition copy G p s P C A t B u a g' i j old new
 (F:ArithmeticRankedSubstitutionSupply.source G s P)(M:derives G (models p))(CM:derives G (ArithmeticStampCopySupply.copy_graph s C))(CP:derives G (ArithmeticGuardedContractumAmbient.copy s C a))
 (E:derives G (Eq (s 30)(lam A t)))(N:derives G (Eq (s 36)(lam B u)))(O:derives G (marked p (s 28)(s 29) A t (s 31)(s 32) i j old))
 (W:derives G (part p (s 9)(s 35) B u a g' (new 0)(new 1)(new 2)(new 3)(new 4)(new 5)(new 6))):derives G (marked p (s 9)(s 35) B u a g' i j new).
Proof.
 pose proof (ArithmeticWorkerLambdaInterface.compare G s P C p A t B u a g' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F M CM CP E N (and_left _ _ _ O) W) as eq.
 apply and_intro;[exact W|apply and_intro;eapply transitivity;[get O|get eq|get O|get eq]].
Defined.
Definition sweep G p d s y v b c h z i j old new
 (F:stepframe G p true true s d y v b c h z)(B:ArithmeticRankedRedexCases.right G (ArithmeticRankedRedexProgram.Binder true)(pars p) s)
 (O:derives G (marked p (s 0)(s 1)(s 2)(s 3)(bind (s 11)(s 10)(s 4)(s 5))(s 11)i j old))
 (W:derives G (part p d (s 1) y v (bind (s 11)(s 10)b c)(s 11)(new 0)(new 1)(new 2)(new 3)(new 4)(new 5)(new 6))):
 derives G (marked p d (s 1) y v (bind (s 11)(s 10)b c)(s 11)i j new).
Proof.
 pose proof (ArithmeticUniformSweepStructural.observer _ _ _ _ _ _ _ _ _ _ _ _ F) as M.
 assert (R:derives G (row p d (Succ(s 1)) v c (s 7) z)) by (eapply and_left;exact (ArithmeticUniformSweepStructural.right _ _ _ _ _ _ _ _ _ _ _ _ F)).
 pose proof (recover G (pars p) p (s 0)(Succ(s 1))(s 0)(s 1)(s 2)(s 3)(s 11)(s 10)(s 4)(s 5)(s 7)(s 9) _ _ _ _ _ _ _ (s 11) ltac:(get M) M B (and_left _ _ _ O)) as was.
 pose proof (recover G (pars p) p d (Succ(s 1)) d (s 1) y v (s 11)(s 10) b c (s 7) z _ _ _ _ _ _ _ (s 11) ltac:(get M) M (and_left _ _ _ R) W) as now.
 apply and_intro;[exact W|apply and_intro];eapply transitivity;[get O|eapply transitivity;[apply symmetry;get was|get now]|get O|eapply transitivity;[apply symmetry;get was|get now]].
Qed.
End ArithmeticRetainedBodyInterface.
Print Assumptions ArithmeticRetainedBodyInterface.origin.
Print Assumptions ArithmeticRetainedBodyInterface.copy.
Print Assumptions ArithmeticRetainedBodyInterface.sweep.
