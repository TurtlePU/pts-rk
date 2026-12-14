(** Three connected physical contractions. A worker copies an original
    lambda as its contractum, a second worker installs it at a selected
    variable, and the application so obtained fires. Both earlier copy
    graphs and the original lambda's lexical guard are read from the
    respective certified firings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram
 ArithmeticRankedOccurrenceInduction ArithmeticLiftedPassInvariant ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticUniformStampObservers
 ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticSharedApplicationReturn
 ArithmeticSelectedStampProgram ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences
 ArithmeticLambdaCallOrigin ArithmeticTypedOffsetPrefix ArithmeticFreshProductGrades ArithmeticFusedOccurrenceCopy
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyReductive ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyFlow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation frm:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation dec:=ArithmeticFusedOccurrenceCopySweep.decorated. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].

Record firing G fp:=Firing {
 observer:fs; family:fs; before:fs; after:fs; price:term; old:bool;
 layout:ArithmeticOffsetSubstitutionSetup.parameters; motive:ArithmeticRankedOccurrenceInduction.motive;
 init:fs; base:term; bound:term; clock:term; graph:term; mark:term; flag:term;
 space:derives G(shared observer fp init base bound clock);
 at_node:site G(ArithmeticLiftedPassInvariant.decorate motive)observer family price(op old)before(after 9);
 passes:derives G(edges family old before after);
 frame:frm G observer old before price after layout;
 comparison:derives G(align before after);
 certificate:derives G(cert(worker observer before after price)graph mark flag)
}.
Arguments observer {_ _} _. Arguments before {_ _} _. Arguments after {_ _} _. Arguments price {_ _} _. Arguments old {_ _} _.
Arguments mark {_ _} _. Arguments frame {_ _} _. Arguments comparison {_ _} _.
Definition copied G fp (F:firing G fp):derives G(move (box fp) Zero (after F 6)(after F 7)(after F 3)(after F 11)(after F 9)(mark F)).
Proof. destruct F;eapply ArithmeticFusedOccurrenceCopy.actual;eassumption. Defined.
Definition models G fp (F:firing G fp):derives G(cm(box fp)).
Proof. pose (room:=space _ _ F);pose (inc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ room)));eapply and_left;eapply and_right;exact inc. Defined.
Definition rename_fields G cb x l t b u a x' l' t' b' u' a'
 (X:derives G(Eq x x'))(L:derives G(Eq l l'))(T:derives G(Eq t t'))(B:derives G(Eq b b'))(U:derives G(Eq u u'))(A:derives G(Eq a a'))
 (H:derives G(move cb Zero x l t b u a)):derives G(move cb Zero x' l' t' b' u' a').
Proof. apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact H]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact H]];repeat first[split|apply eq_reflexivity|assumption|exact tt]. Defined.

Section Steps.
Context (G:list formula)(X:ArithmeticSelectedStampWitness.settings)(fp p q ap origs s r:fs)(form insert:firing G fp)
 (d E c t F b U V al ah bl bh:term)(bOld:bool)(A:ArithmeticRankedOccurrenceInduction.motive)(P:ArithmeticOffsetSubstitutionSetup.parameters)
 (R:derives G(ready X))(O:derives G(origin X ap b U V al ah bl bh))
 (prefix:derives G(ArithmeticTypedOffsetPrefix.state (ArithmeticSelectedStampWitness.prefixes X)(Succ(ap 0))(ArithmeticFreshProductGrades.ctx ap) Zero E))
 (original:derives G(orig X (Add(Succ(ap 0))Zero)E(var c)t F origs))
 (form_body:derives G(Eq(after form 3)(lam(ap 2)b)))(form_label:derives G(Eq(after form 11)(bind(ap 5)(ap 7)al bl)))
 (insert_body:derives G(Eq(after insert 3)(app(var c)t)))(insert_label:derives G(Eq(after insert 11)(stamp(origs 5)(origs 10)(origs 12))))
 (arg_term:derives G(Eq(after insert 6)(after form 9)))(arg_stamp:derives G(Eq(after insert 7)(mark form)))
 (entered:derives G(Eq(after insert 9)(app(s 2)(s 3))))(entered_label:derives G(Eq(mark insert)(stamp(s 10)(s 4)(s 5))))
 (S:site G(dec A)p q d(op bOld)s(r 9))(step:derives G(call(dec A)p d bOld s r))(F0:frm G p bOld s d r P).
Theorem compare:derives G(align s r).
Proof.
 pose (I:=rename_fields G (box fp) _ _ _ _ _ _ _ _ _ _ _ _ arg_term arg_stamp insert_body insert_label entered entered_label (copied G fp insert)).
 pose (L:=rename_fields G (box fp) _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G _)(eq_reflexivity G _) form_body form_label (eq_reflexivity G _)(eq_reflexivity G _) (copied G fp form)).
 pose (w:=observer form);pose (bs:=before form);pose (br:=after form);pose (fr:=frame form).
 eapply (ArithmeticFusedOccurrenceCopyReductive.at_site G X w p q (box fp)(box fp)origs ap s r d bOld A P Zero E c t F b U V al ah bl bh
 (after form 9)(mark form)(price form)(bs 1)(br 6)(br 7)(bs 7)(br 8) Zero (Succ(bs 1)));
 [exact R|exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)|exact (models G fp form)|exact (models G fp insert)|
 exact O|exact prefix|exact original|eapply and_left;exact (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr)|
 exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)|exact L| |exact I|exact S|exact step|exact F0].
 pose (inside:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact inside].
 repeat first[split|apply eq_reflexivity|exact tt|exact form_body|exact form_label|apply symmetry;eapply and_left;exact (comparison form)].
Qed.
Theorem advance Z (go:forall K f C l h,ext G K f->derives K(cert(rs f(worker p s r d))C l h)->
 derives K(post(rs f p)(rs f s)(rs f r)(rn f d)l h)->derives K(rename_formula f Z)):derives G Z.
Proof. exact (ArithmeticUniformSweepBeta.advance G p bOld s d r P Z F0 compare go). Qed.
End Steps.
End ArithmeticFusedOccurrenceCopyFlow.
Print Assumptions ArithmeticFusedOccurrenceCopyFlow.advance.
