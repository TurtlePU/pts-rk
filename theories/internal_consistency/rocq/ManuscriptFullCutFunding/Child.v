(** The actual premise-list serialization selects a common donor digit.
    Its parent selects the receiving digit in the very same trace. *)
From Stdlib Require Import List.
From SourceInduction Require SourceLengths PacketSchedule.
From ManuscriptFullCutFunding Require Price.
From ManuscriptFormationStages Require ChildList.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Application.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedDigits ArithmeticTowerRowSyntax ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticBoundedDigitSubstitution
 ArithmeticSourceStageSelection ArithmeticTypedSourceApplicationRules ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pos t i:=(SourceLengths.index 814(t 15)i).
Local Abbreviation mark t i x:=(ArithmeticBoundedDigits.digitF(t 14)(t 13)(pos t i)x).
Local Abbreviation bin t:=(SourceLengths.binary_row(t 20)(t 21)).
Definition rows (t:env)c cs bp hi bl lo W z:=And(bin t c bp hi)(And(bin t cs bl lo)
 (And(Le(Succ(Succ(Succ lo)))hi)(And(Le hi(t 10))(And(mark t lo W)(mark t hi z))))).
Lemma moved t c cs bp hi bl lo W z f:rename_formula f(rows t c cs bp hi bl lo W z)=
 rows(act f t)(rn f c)(rn f cs)(rn f bp)(rn f hi)(rn f bl)(rn f lo)(rn f W)(rn f z).
Proof. unfold rows;cbn [rename_formula];rewrite !SourceLengths.binary_ren,!ArithmeticBoundedDigitSubstitution.bounded_digit_rename,
 !SourceLengths.index_ren;reflexivity. Qed.
Definition use G t c cs Z:=forall J f,mv G J f->forall bp hi bl lo W z,
 derives J(rows(act f t)(rn f c)(rn f cs)bp hi bl lo W z)->derives J(rename_formula f Z).
Lemma carry G J f t c cs Z (m:mv G J f)(go:use G t c cs Z):use J(act f t)(rn f c)(rn f cs)(rename_formula f Z).
Proof. intros I l ml bp hi bl lo W z facts. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go I (fun i=>l(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m ml)bp hi bl lo W z).
 unfold rows,act in *;rewrite !ArithmeticEquality.rename_term_comp in facts;exact facts. Qed.

Theorem at_lengths G t c cs bp hi bl lo Z (entry:derives G(TraceEntry.entry t))(parent:derives G(bin t c bp hi))
 (listrow:derives G(bin t cs bl lo))(gap:le G(Succ(Succ(Succ lo)))hi)(size:le G hi(t 10))(go:use G t c cs Z):derives G Z.
Proof.
 pose(frame:=and_left _ _ _ entry). pose(sg:=and_left _ _ _(and_right _ _ _(and_right _ _ _ frame))).
 assert(stop:le G(Formation.stop t)(t 11)).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact(PriorOccurrence.inside _ (TraceEntry.initial t) Zero frame(zero _ _)). }
 pose(high:=transitive _ _ _ _ (SourceLengths.index_mono 814 G(t 15)hi(t 10)size)stop).
 pose(before:=ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _ gap))).
 pose(low:=transitive _ _ _ _ (SourceLengths.index_mono 814 G(t 15)lo hi before)high).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (pos t lo)_ sg low);intros J f W m _ lower.
 pose proof(m _ sg)as tower;rewrite ArithmeticTowerRowSyntax.segment_rename in tower.
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (rn f(pos t hi))_ tower(m _ high));intros I l z ml _ upper.
 set(v:=fun i=>l(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m ml).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I v both(rn v bp)(rn v hi)(rn v bl)(rn v lo)(rn l W)z).
 pose proof(both _ parent)as old;rewrite SourceLengths.binary_ren in old.
 pose proof(both _ listrow)as kids;rewrite SourceLengths.binary_ren in kids.
 pose proof(ml _ lower)as first;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!ArithmeticEquality.rename_term_comp,SourceLengths.index_ren in first.
 rewrite !ArithmeticEquality.rename_term_comp,SourceLengths.index_ren in upper.
 exact(and_intro _ _ _ old(and_intro _ _ _ kids(and_intro _ _ _ (both _ gap)(and_intro _ _ _ (both _ size)(and_intro _ _ _ first upper))))).
Qed.
Theorem from_bits G t a p q bp hi Z (c:=ManuscriptFullCutFunding.Price.key a p q)
 (entry:derives G(TraceEntry.entry t))(parent:derives G(bin t c bp hi))(size:le G hi(t 10))
 (go:use G t c(codes[p;q])Z):derives G Z.
Proof.
 eapply(ChildList.child_list G(t 20)(t 21)(RuleGraph.label RuleGraph.application a)(nc 6)
   (codes[a 0;a 1;a 4;a 5;a 6;a 7])(codes[p;q])bp hi Z(and_left _ _ _(and_left _ _ _ entry))parent).
 intros J f m bl lo listrow gap.
 pose proof(m _ entry)as moved_entry;rewrite TraceEntry.entry_ren in moved_entry.
 pose proof(m _ parent)as old;rewrite SourceLengths.binary_ren in old.
 exact(at_lengths J(act f t)(rn f c)(rn f(codes[p;q]))(rn f bp)(rn f hi)bl lo _ moved_entry old listrow gap(m _ size)(carry _ _ _ _ _ _ _ m go)).
Qed.

Theorem from_occurrence G t a p q Z (c:=ManuscriptFullCutFunding.Price.key a p q)
 (entry:derives G(TraceEntry.entry t))
 (app:derives G(fact(t 21)(Succ(t 20))Tree[c;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)c))(go:use G t c(codes[p;q])Z):derives G Z.
Proof.
 pose(frame:=and_left _ _ _ entry). pose(point:=and_left _ _ _(and_right _ _ _ frame)).
 pose(bytes:=Binary.from_occurrence _ _ _ _ _ _ c(and_left _ _ _ frame)(and_left _ _ _ point)(Payment.within _ _ _ _ _ 0 app)occ).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact bytes].
 match goal with |-derives (?F::?C) _ => pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(t 20)F);
   pose(row:=and_left _ _ _(here C F));pose(size:=and_right _ _ _(here C F))end.
 pose proof(m _ entry)as moved_entry;rewrite TraceEntry.entry_ren in moved_entry.
 pose(next:=carry _ _ _ _ _ _ _ m go).
 unfold c,ManuscriptFullCutFunding.Price.key in next;rewrite Application.code_ren,ArithmeticTypedSourceApplicationRules.codes_rename in next.
 refine(from_bits _ _ _ _ _ (Var 1)(Var 0)_ moved_entry _ size next).
 unfold ManuscriptFullCutFunding.Price.key;rewrite <-Application.code_ren;exact row.
Qed.
Print Assumptions from_bits.
Print Assumptions from_occurrence.

(** Identify values already opened by another stage at these same positions. *)
Theorem previous G t c cs bp hi bl lo W z W0 z0
 (data:derives G(rows t c cs bp hi bl lo W z))
 (lower:derives G(mark t lo W0))(upper:derives G(mark t hi z0)):
 derives G(And(Eq W W0)(Eq z z0)).
Proof.
 pose(digits:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ data)))).
 exact(and_intro _ _ _ (ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ (and_left _ _ _ digits)lower)
  (ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ (and_right _ _ _ digits)upper)).
Qed.
Print Assumptions previous.
