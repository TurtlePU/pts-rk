(** The domain equality and the dependent-body equality share the digit
    selected by their physical premise list. *)
From Stdlib Require Import List Lia.
From ManuscriptTransportDigits Require Digit Packets.
From ManuscriptSignedBinders Require Transport.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredRules Require Classifier.
From SourceInduction Require PacketSchedule.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds ArithmeticTreeCodes.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition fields (b:bool)(a:env):=[a 0;a 1;a 4;a 5;a 6;a 7;a 8;a 9]++(if b then [] else [a 10]).
Definition tag (b:bool):=if b then nc 12 else nc 13.
Lemma layout b a p q u:Transport.root b a p q u=
 pair_term(RuleGraph.label(Fields.op b)a)(pair_term(pair_term(tag b)(codes(fields b a)))(codes(Transport.keys b p q u))).
Proof. destruct b;reflexivity. Qed.
Definition all G b a p q u lo:=forall i,i<length(Transport.keys b p q u)->
 derives G(PacketSchedule.packet Classifier.joint lo(nth i(Transport.keys b p q u)Zero)(nth i(RuleGraph.kids(Fields.op b)a)Zero)).
Theorem from_inputs G b e a p q u Z (data:Transport.inputs G b e a p q u)
 (use:forall J f,mv G J f->forall lo,le J(rn f(e 0))lo->le J(it 5396 lo)(rn f(t e 0))->
 all J b(act f a)(rn f p)(rn f q)(rn f u)lo->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof data as original_data. destruct original_data as [[[[w gd] cap] site] kids].
 pose(entry:=Agreement.entry _ _ _ (Fold.trace _ _ w)).
 rewrite layout in cap. unfold Transport.loc in site;rewrite layout in site.
 eapply(Digit.from_node G (t e) (RuleGraph.label(Fields.op b)a)(tag b)(fields b a)(codes(Transport.keys b p q u)) Z ltac:(destruct b;cbn [fields length app];lia) entry cap site).
 intros J f m bytes l lo bits hit top low high.
   pose(data':=Transport.move G J f b e a p q u m data).
   apply(use J f m lo);[rewrite (Fold.source_width _ _ w);exact low|exact high|].
   intros i ok.
   destruct data' as [[[[w' _] _] _] ports].
   pose(tree:=snd(ports i ok)).
   rewrite (Fold.source_width _ _ w'),(Fold.source_table _ _ w') in tree.
   rewrite ArithmeticTypedSourceApplicationRules.codes_rename in bits.
   assert(mapped:map(rn f)(Transport.keys b p q u)=Transport.keys b(rn f p)(rn f q)(rn f u))by(destruct b;reflexivity).
   rewrite mapped in bits.
   apply(Packets.at_slot J(t(act f e)) _ bytes l lo i _ (Agreement.entry _ _ _ (Fold.trace _ _ w'))ok bits hit top tree).
Qed.
Theorem physical G b e a p q u Z (data:Transport.inputs G b e a p q u)
 (use:forall J f,mv G J f->forall lo,le J(rn f(e 0))lo->le J(it 5396 lo)(rn f(t e 0))->
 (forall g k,ManuscriptBinderSources.Intake.physical J(rn f(e 0))(rn f(e 1))lo b(ManuscriptBinderSources.Fields.regs b(act f a)g k)(rn f p)(rn f q)(rn f u))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(from_inputs _ _ _ _ _ _ _ _ data);intros J f m lo low high packets.
 apply(use J f m lo low high);intros g k.
 destruct(Transport.move G J f b e a p q u m data)as [[[[w gd] cap] pos] kids].
 destruct b;constructor;try exact tt.
 all:first[exact(snd(kids 0 ltac:(cbn;lia)))|exact(snd(kids 2 ltac:(cbn;lia)))|
 exact(Joint.read _ _ _ _ _ _ _ _ _ _ low (snd(kids 0 ltac:(cbn;lia)))(and_left _ _ _(packets 0 ltac:(cbn;lia))))|
 exact(Joint.read _ _ _ _ _ _ _ _ _ _ low (snd(kids 1 ltac:(cbn;lia)))(and_left _ _ _(packets 1 ltac:(cbn;lia))))].
Qed.
Print Assumptions from_inputs.
Print Assumptions physical.
