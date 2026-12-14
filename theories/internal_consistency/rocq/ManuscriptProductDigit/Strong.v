(** Inspect the physical premise list once. Its two equality packets and
    the ten-block reserve all use the same digit of the original trace. *)
From Stdlib Require Import List Lia.
From SourceInduction Require SourceLengths PacketSchedule.
From ManuscriptSignedBinders Require SourceBank Transport.
From ManuscriptTransportDigits Require Digit Endpoint.
From ManuscriptWholePair Require Children.
From ManuscriptBinderBudget Require Length.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution
 ArithmeticSourceStageSelection ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticCallSyntax ArithmeticTowerFixedIteration.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation t:=Query.trace.
Local Abbreviation node j tag xs cs:=(pair_term j(pair_term(pair_term tag(codes xs))cs)).
Definition use G tr cs Z:=forall J f,mv G J f->forall b l lo,
 derives J(SourceLengths.binary_row(rn f(tr 20))(rn f(tr 21))(rn f cs)b l)->
 derives J(Digit.mark(act f tr)l lo)->le J l(rn f(tr 10))->
 le J(rn f(tr 20))lo->le J(it 8140 lo)(rn f(tr 0))->derives J(rename_formula f Z).
Lemma carry G tr cs Z J f(m:mv G J f)(go:use G tr cs Z):use J(act f tr)(rn f cs)(rename_formula f Z).
Proof.
 intros K g v b l lo bin dg top low high. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go K _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)b l lo);try exact dg.
 all:unfold act,Digit.mark,Digit.pos in *;rewrite !ArithmeticEquality.rename_term_comp in *;assumption.
Qed.
Lemma priced G tr cs b l h Z(entry:derives G(TraceEntry.entry tr))
 (bin:derives G(SourceLengths.binary_row(tr 20)(tr 21)cs b l))
 (gap:le G(ArithmeticTowerFixedIteration.advance 10 l)h)(bound:le G h(tr 10))(go:use G tr cs Z):derives G Z.
Proof.
 pose(short:=gap). do 10 apply ArithmeticCallBounds.forget_successor in short.
 eapply(SourceBank.obtain G tr l h Z entry gap bound);intros J f m lo digit low high.
 pose proof(m _ bin)as bits;rewrite SourceLengths.binary_ren in bits.
 exact(go J f m(rn f b)(rn f l)lo bits digit(m _ (transitive _ _ _ _ short bound))low high).
Qed.
Lemma at_node G tr j tag xs cs Z(count:7<=length xs)(entry:derives G(TraceEntry.entry tr))
 (cap:le G(node j tag xs cs)(tr 8))(loc:derives G(PhysicalOccurrence.occurs(tr 20)(tr 8)(node j tag xs cs)))
 (go:use G tr cs Z):derives G Z.
Proof.
 pose(frame:=and_left _ _ _ entry). pose(src:=and_left _ _ _ frame).
 pose(root:=and_left _ _ _(and_left _ _ _(and_right _ _ _ frame))).
 pose(bytes:=Binary.from_occurrence _ _ _ _ _ _ _ src root
   (transitive _ _ _ _ cap(Payment.within _ _ _ _ _ 0 root))loc).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact bytes].
 match goal with |-derives (?T::?Ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(tr 20)T);
 pose(bin:=and_left _ _ _(here Ctx T));pose(size:=and_right _ _ _(here Ctx T))end.
 pose proof(m _ src)as raw;rewrite model_rename in raw.
 pose(next:=carry _ _ _ _ _ _ m go).
 pose proof(m _ entry)as start;rewrite TraceEntry.entry_ren in start.
 clearbody bin;unfold shift_term in bin;cbn [ArithmeticQuantifierBlocks.raise]in bin.
 match type of bin with derives ?Ctx _ => change(derives Ctx(SourceLengths.binary_row(rn(fun i=>2+i)(tr 20))
   (rn(fun i=>2+i)(tr 21))(rn(fun i=>2+i)(node j tag xs cs))(Var 1)(Var 0)))in bin end.
 rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in bin.
 eapply(Length.child_list _ _ _ _ _ _ _ _ _ _ ltac:(rewrite length_map;exact count)raw bin).
 intros J f shift b l bits gap.
 pose proof(shift _ start)as ent;rewrite TraceEntry.entry_ren in ent.
 exact(priced J (act f(act(fun i=>2+i)tr)) _ b l _ _ ent bits gap(shift _ size)(carry _ _ _ _ _ _ shift next)).
Qed.

Theorem from_inputs G b e a p q u Z (data:Transport.inputs G b e a p q u)
 (go:forall J f,mv G J f->forall lo,le J(rn f(e 0))lo->le J(it 8140 lo)(rn f(t e 0))->
 Endpoint.all J b(act f a)(rn f p)(rn f q)(rn f u)lo->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof data as source. destruct source as [[[[w gd] cap] site] kids].
 pose(entry:=Agreement.entry _ _ _ (Fold.trace _ _ w)).
 rewrite Endpoint.layout in cap;unfold Transport.loc in site;rewrite Endpoint.layout in site.
 eapply(at_node G(t e)(RuleGraph.label(Fields.op b)a)(Endpoint.tag b)(Endpoint.fields b a)(codes(Transport.keys b p q u))
  Z ltac:(destruct b;cbn [Endpoint.fields length app];lia)entry cap site).
 intros J f m bytes l lo bits hit lim low high.
 apply(go J f m lo);[rewrite (Fold.source_width _ _ w);exact low|exact high|].
 pose(data':=Transport.move G J f b e a p q u m data).
 destruct data' as [[[[w' _] _] _] ports].
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in bits.
 assert(mapped:map(rn f)(Transport.keys b p q u)=Transport.keys b(rn f p)(rn f q)(rn f u))by(destruct b;reflexivity).
 rewrite mapped in bits.
 pose(cs:=Transport.keys b(rn f p)(rn f q)(rn f u)).
 pose(inside:=Payment.within _ _ _ _ _ 0 bits).
 intros i ok. pose(tree:=snd(ports i ok)).
 rewrite (Fold.source_width _ _ w'),(Fold.source_table _ _ w') in tree.
 apply(SourceBank.member J(t(act f e))lo _ _ (codes cs)bytes l(Agreement.entry _ _ _ (Fold.trace _ _ w'))
  lim hit tree bits).
 apply(Children.member _ _ _ cs i ok);split;[apply PhysicalOccurrence.root|exact inside].
Qed.

Theorem physical_strong G(e a:env)p q Z (data:Transport.inputs G true e a p q Zero)
 (go:forall J f,mv G J f->forall lo,le J(rn f(e 0))lo->le J(it 8140 lo)(rn f(t e 0))->
 ManuscriptBinderSources.Intake.physical J(rn f(e 0))(rn f(e 1))lo true(ManuscriptBinderSources.Fields.regs true(act f a)((act f a)13)((act f a)12))(rn f p)(rn f q)Zero->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(from_inputs _ _ _ _ _ _ _ _ data);intros J f m lo low high packets.
 apply(go J f m lo low high).
 destruct(Transport.move G J f true e a p q Zero m data)as [[[[w gd] cap] pos] kids].
 constructor;[exact(snd(kids 0 ltac:(cbn;lia)))| | |exact tt].
 - exact(Joint.read _ _ _ _ _ _ _ _ _ _ low (snd(kids 0 ltac:(cbn;lia)))(and_left _ _ _(packets 0 ltac:(cbn;lia)))).
 - exact(Joint.read _ _ _ _ _ _ _ _ _ _ low (snd(kids 1 ltac:(cbn;lia)))(and_left _ _ _(packets 1 ltac:(cbn;lia)))).
Qed.
Print Assumptions from_inputs.
Print Assumptions physical_strong.
