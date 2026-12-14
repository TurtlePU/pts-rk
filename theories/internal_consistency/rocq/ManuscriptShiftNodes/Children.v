(** Open exactly the subject tagger's typed premise slots.  The other raw
    premises stay in the proof list and need no subject tag. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticEquality ArithmeticTypedSourceApplicationRules.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutPlan.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagInduction TagInductionRules TagPackets.
From ManuscriptShiftNodes Require Node.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Local Abbreviation rn:=rename_term.
Definition wires d m t u (i:nat):=nth i[d;m;t;u]Zero.
Definition slots op a:=RuleGraph.kids(TaggedReplay.instruction op)a.
Definition stored G W R op a ps:=forall i,In i(TagInduction.selected op)->
 derives G(fact R(Succ W)Tree[nth i ps Zero;nth i(slots op a)Zero]).
Lemma typed G op a i (chosen:In i(TagInduction.selected op)):
 derives G(TagPackets.typed(nth i(slots op a)Zero)).
Proof. destruct op;cbn [TagInduction.selected In]in chosen;try contradiction;
 destruct i as [|[|[|i]]];first[apply TagPackets.typed_tj|exfalso;intuition discriminate]. Qed.
Theorem open_rows G W R H op a ps Z (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (tagger:derives G(SubjectTags.model(Storage.ceiling W)H))(rows:stored G W R op a ps)
 (use:forall J f,mv G J f->forall v,Node.prior J(rn f W)(rn f H)op(map(rn f)ps)v->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(pkt:=fun i h=>TagInduction.total G W R H _ _ raw tagger(rows i h)(typed G op a i h)).
 destruct op.
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z);exact(use G (fun i=>i) ltac:(intros F p;rewrite ArithmeticInductionSyntax.rename_identity;exact p)(fun _=>Zero)tt).
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z);exact(use G (fun i=>i) ltac:(intros F p;rewrite ArithmeticInductionSyntax.rename_identity;exact p)(fun _=>Zero)tt).
 - eapply(TagInductionRules.two _ _ _ _ _ _ (pkt 0 ltac:(cbn;auto))(pkt 1 ltac:(cbn;auto))).
   intros J f m d l t u first second;change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 0))d l)in first;rewrite CutPlan.slot_ren in first.
   change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 1))t u)in second;rewrite CutPlan.slot_ren in second.
   exact(use J f m(wires d l t u)(first,second)).
 - eapply(TagInductionRules.two _ _ _ _ _ _ (pkt 0 ltac:(cbn;auto))(pkt 2 ltac:(cbn;auto))).
   intros J f m d l t u first second;change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 0))d l)in first;rewrite CutPlan.slot_ren in first.
   change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 2))t u)in second;rewrite CutPlan.slot_ren in second.
   exact(use J f m(wires d l t u)(first,second)).
 - eapply(TagInductionRules.two _ _ _ _ _ _ (pkt 0 ltac:(cbn;auto))(pkt 1 ltac:(cbn;auto))).
   intros J f m d l t u first second;change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 0))d l)in first;rewrite CutPlan.slot_ren in first.
   change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 1))t u)in second;rewrite CutPlan.slot_ren in second.
   exact(use J f m(wires d l t u)(first,second)).
 - eapply(TagPackets.open_packet _ _ _ _ _ (pkt 0 ltac:(cbn;auto))).
   intros J f m d l first;change(RuleStorage.ready J (rn f W)(rn f H)(rn f(CutPlan.at_slot ps 0))d l)in first;rewrite CutPlan.slot_ren in first;exact(use J f m(wires d l Zero Zero)first).
Qed.
Print Assumptions open_rows.
