(** Recover ordinary tickets and classifier witnesses from the same
    occurrences in a strengthened child-list ticket. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRules Require Classifier Generic Ports Logical.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptTraceRegularity Require Children Trace.
From ManuscriptArithmeticPass Require Workspace.
From SourceInduction Require Import PacketRows.
From SourceInduction Require Assembler PacketSchedule LiteralChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Local Abbreviation slots:=LiteralChildren.slots.
Local Abbreviation packet:=PacketSchedule.packet.
Definition ticket W R lo out k a ps:=
 Assembler.ticket(length(RuleGraph.kids k a))2442 Classifier.joint W R out(codes ps)(RuleGraph.kids k a)lo.

Lemma forget_slots G W R lo:forall ps js, length ps=length js -> le G(codes ps)W ->
 derives G(slots(length js)Classifier.joint W R lo(codes ps)js) ->
 derives G(slots(length js)Joint.joint W R lo(codes ps)js).
Proof.
 induction ps as [|p ps rec]; intros [|j js] len bound rows;try discriminate;[exact rows|].
 pose(parts:=Children.next G(length js)Classifier.joint W R lo p(codes ps)j js(codes(p::ps))(eq_reflexivity _ _)rows).
 change(le G(pair_term p(codes ps))W)in bound.
 assert(small:le G(codes ps)W)by(PacketRows.component bound).
 apply(LiteralChildren.install_cell _ _ _ _ _ _ _ _ _ p(codes ps));[PacketRows.component bound|exact small|].
 apply and_intro;[apply eq_reflexivity|]. apply and_intro;[exact(and_left _ _ _ parts)|].
 apply and_intro;[|apply(rec js);[cbn in len;lia|exact small|exact(and_right _ _ _(and_right _ _ _ parts))]].
 pose proof(and_left _ _ _(and_right _ _ _ parts))as has;rewrite Classifier.components in has.
 exact(and_left _ _ _ has).
Qed.

Theorem forget G W R lo out k a ps (size:length ps=length(RuleGraph.kids k a))
 (node:derives G(tree W R(RuleGraph.digit k a ps)(RuleGraph.label k a)))
 (bill:derives G(ticket W R lo out k a ps)):derives G(Ports.ticket W R lo out k a ps).
Proof.
 pose proof(Workspace.field _ _ _ _ _ 0 node)as key;cbn[nth]in key;change(le G(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)(codes ps)))W)in key.
 apply and_intro;[exact(and_left _ _ _ bill)|]. apply and_intro;[exact(and_left _ _ _(and_right _ _ _ bill))|].
 apply forget_slots;[exact size|PacketRows.component key|exact(and_right _ _ _(and_right _ _ _ bill))].
Qed.

Definition entry W R lo p j:=And(tree W R p j)(packet Classifier.joint lo p j).
Lemma indexed G W R lo:forall ps js i,
 length ps=length js -> i<length ps ->
 derives G(slots(length js)Classifier.joint W R lo(codes ps)js) ->
 derives G(entry W R lo(nth i ps Zero)(nth i js Zero)).
Proof.
 induction ps as [|p ps rec]; intros [|j js] i len index rows;try discriminate;try (cbn in index;lia).
 pose(next:=Children.next G(length js)Classifier.joint W R lo p(codes ps)j js(codes(p::ps))(eq_reflexivity _ _)rows).
 destruct i as [|i];[exact(and_intro _ _ _ (and_left _ _ _ next)(and_left _ _ _(and_right _ _ _ next)))|].
 apply(rec js i);[cbn in len;lia|cbn in index;lia|exact(and_right _ _ _(and_right _ _ _ next))].
Qed.

Theorem classifier G W R lo out k a ps i d D l r T (size:length ps=length(RuleGraph.kids k a))
 (index:i<length ps)(label:nth i(RuleGraph.kids k a)Zero=ej d D l r T)
 (paid:derives G(ticket W R lo out k a ps)):derives G(Reserve.typed lo d D T(nth i ps Zero)).
Proof.
 pose proof(indexed _ _ _ _ _ _ _ size index(and_right _ _ _(and_right _ _ _ paid)))as item.
 rewrite label in item.
 exact(Classifier.read _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ paid)(and_left _ _ _ item)(and_right _ _ _ item)).
Qed.

Definition reflexivity_rule:Generic.at_rule Classifier.joint RuleGraph.reflexivity_rule.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 pose(bill:=forget _ _ _ _ _ _ _ _ size node credit).
 pose(sides:=Logical.reflexivity_rule G W R lo out a ps size raw node guard bill).
 assert(valid:0<length ps)by(rewrite size;cbn;lia).
 pose(item:=Ports.child _ _ _ _ _ _ _ _ 0 size valid bill).
 apply(Classifier.put _ _ _ _ _ _ _ _ sides).
 eapply Classifier.grow;[exact(Ports.grow _ _ _ _ _ _ _ _ bill)|apply(Conversion.premise G RuleGraph.reflexivity_rule a ps 0)|].
 eapply(Trace.specialize _ Joint.extra);[exact(and_left _ _ _ bill)|exact(and_left _ _ _ item)|exact(and_right _ _ _ item)].
Qed.
Print Assumptions forget.
Print Assumptions classifier.
Print Assumptions reflexivity_rule.
