(** The fixed lambda interface passes through an arbitrary physical beta
    at a retained body. When a selected source variable later exposes a
    lambda with that interface, its real calling application compares and
    pays the next contractum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticUniformLambdaView ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticOriginalApplicationOccurrences ArithmeticLambdaCallOrigin ArithmeticTypedOffsetPrefix ArithmeticFreshProductGrades ArithmeticFusedSymbolicApplicationGrade
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyFlow ArithmeticFusedOccurrenceCopySweep
 ArithmeticFusedOccurrenceCopySweepRead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyTransport
 ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyInterfaceUse.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation part:=ArithmeticUniformLambdaView.parts.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation firing:=ArithmeticFusedOccurrenceCopyFlow.firing.
Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyFlow.observer. Local Abbreviation before:=ArithmeticFusedOccurrenceCopyFlow.before.
Local Abbreviation after:=ArithmeticFusedOccurrenceCopyFlow.after. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyFlow.mark.
Local Abbreviation price:=ArithmeticFusedOccurrenceCopyFlow.price. Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation dec:=ArithmeticFusedOccurrenceCopySweep.decorated.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem at_copy G fp w (F:firing G fp) N i j (W:derives G(model w))
 (L:derives G(reading w N (after F 3)(after F 11)i j))
 (E:derives G(post(obs F)(before F)(after F)(price F)(mark F)(ArithmeticFusedOccurrenceCopyFlow.flag G fp F))):
 derives G(reading(pars(obs F))(before F 1)(after F 9)(mark F)i j).
Proof.
 pose (p:=obs F);pose (s:=before F);pose (r:=after F);pose (d:=price F);pose (fr:=ArithmeticFusedOccurrenceCopyFlow.frame F).
 pose (M:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 eapply (ArithmeticFusedOccurrenceCopyTransport.copy G w p p (box fp)(s 1)(r 6)(r 7)(s 7)(r 8)N d(r 3)(r 11)i j
 Zero (Succ(s 1))(s 1)(r 9)(mark F)d(s 10)(ArithmeticFusedOccurrenceCopyFlow.flag G fp F));
 [exact W|exact M|exact M|exact (ArithmeticFusedOccurrenceCopyFlow.models G fp F)|exact L|
 eapply and_left;exact (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr)|exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)|
 exact (ArithmeticFusedOccurrenceCopyFlow.copied G fp F)| |get E].
 pose (V:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact V].
 repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;eapply and_left;exact (ArithmeticFusedOccurrenceCopyFlow.comparison F)].
Qed.
Definition point G p n t l u a i j (T:derives G(Eq u t))(L:derives G(Eq a l))
 (R:derives G(reading p n t l i j)):derives G(reading p n u a i j).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p t l n i j);[exact R|].
 intros K f s mv bounds data;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 eapply (ArithmeticFusedOccurrenceCopyInterface.pack K (ren f p) _ _ _ _ _ s 0).
 - intros z B;apply bounds;replace (z+0) with z by lia;exact B.
 - apply and_intro;[eapply transitivity;[exact (mv _ T)|get data]|apply and_intro;[eapply transitivity;[exact (mv _ L)|get data]|get data]].
Qed.
Definition finish G p n A b l i j d m g al bl ag bg dom h h'
 (M:derives G(models p))(seen:derives G(reading(pars p)n (lam A b)l i j))(target:derives G(part p d m A b l g al bl ag bg dom h h')):
 derives G(And(Eq i dom)(Eq j bg)).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true (pars p)(lam A b)l n i j);[exact seen|].
 intros K f s mv bounds data.
 change (derives K (ArithmeticFusedOccurrenceCopySweepCode.side (rn f((pars p)0))(rn f((pars p)1))
 (rn f n)(rn f(lam A b))(rn f l)(rn f i)(rn f j)s 0)) in data;rewrite ArithmeticBinaryConstructors.binary_rename in data.
 pose proof (mv _ M) as mm;rewrite ArithmeticUniformStampObservers.models_ren in mm.
 pose proof (mv _ target) as end0;rewrite ArithmeticUniformLambdaView.parts_ren in end0.
 exact (ArithmeticFusedOccurrenceCopySweepRead.reading K (ren f p)(ren f p) _ _ _ _ _ _ s 0 _ _ _ _ _ _ _ _ _ _ mm mm data end0).
Qed.
Theorem compare G X w p q cb original ap s r d old A P
 k E c t F b U V al ah bl bh repl label N
 (T:derives G(ready X))(W:derives G(model w))(C:derives G(cm cb))
 (O:derives G(origin X ap b U V al ah bl bh))
 (prefix:derives G(ArithmeticTypedOffsetPrefix.state (ArithmeticSelectedStampWitness.prefixes X)(Succ(ap 0))(ArithmeticFreshProductGrades.ctx ap) k E))
 (app0:derives G(orig X (Add(Succ(ap 0))k) E (var c)t F original))
 (callee:derives G(reading w N repl label (ap 7)(ap 9)))
 (input:derives G(move cb k repl label (app(var c)t)(stamp(original 5)(original 10)(original 12))
  (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (S:site G(dec A)p q d(op old)s(r 9))(step:derives G(call(dec A)p d old s r))(F0:frame G p old s d r P):derives G(align s r).
Proof.
 pose (M:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F0).
 pose (edge:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ step)).
 pose (graphs:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose (same:=ArithmeticFusedSymbolicApplicationGrade.first G X ap p s r cb (ArithmeticLiftedPassStorage.fields p)(s 1)old k E c t F b U V al ah bl bh original repl label
 T C ltac:(get graphs) O prefix app0 input edge ltac:(get M)(snd(ArithmeticUniformSweepSite.checked S))).
 pose (start:=point G w N repl label (s 2)(s 4)(ap 7)(ap 9) ltac:(get same) ltac:(get same) callee).
 pose (pass:=and_left _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs _ _ _ _ _ _ _ step)).
 pose (result:=ArithmeticFusedOccurrenceCopyInterface.sweep G w p N (s 1)(s 2)(s 4)(lam(r 2)(r 3))(r 4)(ap 7)(ap 9)W M start pass).
 pose (score:=finish G p (s 1)(r 2)(r 3)(r 4)(ap 7)(ap 9)d(s 1)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
 M result (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F0)).
 apply and_intro;eapply transitivity;[get same|get score|get same|get score].
Qed.
End ArithmeticFusedOccurrenceCopyInterfaceUse.
Print Assumptions ArithmeticFusedOccurrenceCopyInterfaceUse.at_copy.
Print Assumptions ArithmeticFusedOccurrenceCopyInterfaceUse.compare.
