(** The caller half of a generated contraction is independent of the
    shape of its operator. When the previous worker copies an original
    typed application, its selected-variable guard fixes the new
    operand's grade, including when that operand itself is selected. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticSelectedStampProgram ArithmeticSelectedStampViews
 ArithmeticSelectedStampWitness ArithmeticRankedOccurrenceInduction ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticOriginalApplicationOccurrences ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup
 ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticFusedOccurrenceCopyFlow ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse.
Module ArithmeticFusedOccurrenceCopyCaller.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation sel p n k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p)n k t l g).
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation firing:=ArithmeticFusedOccurrenceCopyFlow.firing.
Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyFlow.observer. Local Abbreviation before:=ArithmeticFusedOccurrenceCopyFlow.before.
Local Abbreviation after:=ArithmeticFusedOccurrenceCopyFlow.after. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyFlow.mark.
Local Abbreviation price:=ArithmeticFusedOccurrenceCopyFlow.price. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition from_entry G prev w p cb n fn x j f a i v d k e l g h cap m N old s
 (R:derives G(model prev))(W:derives G(models w))(P:derives G(model p))(C:derives G(cm cb))
 (right0:derives G(ent prev d n x a i v))(repl:derives G(ent (pars w)cap m e l g h))
 (selected:derives G(sel w N k (app fn x)(stamp j f a)g))
 (action:derives G(move cb k e l (app fn x)(stamp j f a)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (rhs:ArithmeticRankedRedexCases.right G (op old)p s):derives G(And(Eq(s 7)i)(Eq(s 10)j)).
Proof.
 pose (images:=ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C action).
 pose (lex:=ArithmeticSelectedStampViews.application G (guard w)(w 9)(ArithmeticOffsetShiftEnvelopes.limit(w 1))(w 6) N k fn x f a j g ltac:(get W) selected).
 pose (v0:=ArithmeticFusedSymbolicGuardedCopyGrade.copy G prev d n x a i v (pars w)cap m e l g h p(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)
 cb k (guard w)(w 9)(ArithmeticOffsetShiftEnvelopes.limit(w 1))(w 6) N R right0 ltac:(get W) repl P rhs
 C (and_right _ _ _ (and_right _ _ _ images)) (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ W))))) ltac:(get W) (and_right _ _ _ lex)).
 apply and_intro;apply symmetry;[exact v0|get images].
Qed.
Definition scores G X w p cb n D fn x T o k e l g h cap m N old s
 (M:derives G(ready X))(W:derives G(models w))(P:derives G(models p))(C:derives G(cm cb))
 (O:derives G(orig X n D fn x T o))(repl:derives G(ent (pars w)cap m e l g h))
 (selected:derives G(sel w N k (app fn x)(stamp(o 5)(o 10)(o 12))g))
 (action:derives G(move cb k e l (app fn x)(stamp(o 5)(o 10)(o 12))(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (rhs:ArithmeticRankedRedexCases.right G (op old)(pars p) s):derives G(And(Eq(s 7)(o 3))(Eq(s 10)(o 5))).
Proof.
 eapply (from_entry G (src X)w (pars p)cb n fn x (o 5)(o 10)(o 12)(o 3)(o 13) Zero k e l g h cap m N old s);
 [unfold src,model;get M|exact W|get P|exact C| |exact repl|exact selected|exact action|exact rhs].
 pose (st:=and_right _ _ _ (and_right _ _ _ O));eapply and_left;eapply and_right;eapply and_left;do 3 eapply and_right;exact st.
Qed.
Section Physical.
Context (G:list formula)(X:ArithmeticSelectedStampWitness.settings)(fp p q o s r:fs)(prev:firing G fp)
 (n D fn x T d:term)(old:bool)(A:ArithmeticRankedOccurrenceInduction.motive)(P:ArithmeticOffsetSubstitutionSetup.parameters)
 (M:derives G(ready X))(O:derives G(orig X n D fn x T o))
 (old_body:derives G(Eq(after prev 3)(app fn x)))(old_label:derives G(Eq(after prev 11)(stamp(o 5)(o 10)(o 12))))
 (raw:derives G(Eq(after prev 9)(app(s 2)(s 3))))(label:derives G(Eq(mark prev)(stamp(s 10)(s 4)(s 5))))
 (S:site G A p q d(op old)s(r 9)).
Theorem at_site:derives G(And(Eq(s 7)(o 3))(Eq(s 10)(o 5))).
Proof.
 pose (w:=obs prev);pose (a:=after prev);pose (z:=before prev);pose (pr:=ArithmeticFusedOccurrenceCopyFlow.frame prev).
 pose (act:=ArithmeticFusedOccurrenceCopyFlow.rename_fields G (box fp) _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G _)(eq_reflexivity G _)old_body old_label raw label (ArithmeticFusedOccurrenceCopyFlow.copied G fp prev)).
 pose (W:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ pr).
 pose (V:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ pr).
 pose (arg:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ pr))).
 eapply (scores G X w p (box fp)n D fn x T o Zero (a 6)(a 7)(z 7)(a 8)(price prev)(z 1)(Succ(z 1)) old s);
 [exact M|exact W|eapply and_left;exact (ArithmeticUniformSweepSite.supplied0 S)|exact (ArithmeticFusedOccurrenceCopyFlow.models G fp prev)|exact O|exact arg| |exact act|exact (snd(ArithmeticUniformSweepSite.checked S))].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact V].
 repeat first[split|exact tt|apply eq_reflexivity|exact old_body|exact old_label|apply symmetry;eapply and_left;exact (ArithmeticFusedOccurrenceCopyFlow.comparison prev)].
Qed.
Theorem compare (F:frame G p old s d r P)(callee:derives G(reading(pars p)(s 1)(lam(r 2)(r 3))(r 4)(o 3)(o 5))):
 derives G(align s r).
Proof.
 pose (V:=ArithmeticFusedOccurrenceCopyInterfaceUse.finish G p (s 1)(r 2)(r 3)(r 4)(o 3)(o 5)d(s 1)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
 (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F) callee (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F)).
 apply and_intro;eapply transitivity;[get at_site|get V|get at_site|get V].
Qed.
End Physical.
End ArithmeticFusedOccurrenceCopyCaller.
Print Assumptions ArithmeticFusedOccurrenceCopyCaller.at_site.
Print Assumptions ArithmeticFusedOccurrenceCopyCaller.compare.
